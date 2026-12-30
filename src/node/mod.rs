//! Localized `unsafe` trust boundary for all B+ tree node memory, handles, and cursors.
//!
//! Every other module in this crate is `#[forbid(unsafe_code)]` and interacts with tree
//! nodes exclusively through the lifetime-checked handles and cursors exposed here.

mod bulk;
pub(crate) mod cursor;
pub(crate) mod handles;
mod mutate;
mod raw;

use core::borrow::Borrow;

pub(crate) use bulk::BulkBuilder;

pub(crate) use cursor::{LeafCursor, MutableLeafCursor, OwnedLeafCursor};
pub(crate) use handles::{LeafReference, MutableLeaf, NodeReference, RemoveMode};
pub(crate) use raw::{branch_capacity, branch_minimum, leaf_capacity, leaf_minimum};

use raw::{BranchNode, BranchPointer, LeafNode, LeafPointer, NodePointer};

/// Owning container for a B+ tree's raw node allocations.
///
/// Owns all `LeafNode` and `BranchNode` heap allocations, implements `Drop`, `Clone`,
/// `Send`, and `Sync`, and hands out lifetime-checked safe handles to the rest of the crate.
pub(crate) struct TreeStorage<K, V> {
    pub(super) root: Option<NodePointer<K, V>>,
    pub(super) first_leaf: Option<LeafPointer<K, V>>,
    pub(super) last_leaf: Option<LeafPointer<K, V>>,
    pub(super) length: usize,
    pub(super) height: usize,
    #[cfg(feature = "delete_profile")]
    pub(crate) delete_profile: crate::map::DeleteProfile,
}

// SAFETY: `TreeStorage<K, V>` owns all its `K` and `V` values exclusively, just like `BTreeMap<K, V>`.
unsafe impl<K: Send, V: Send> Send for TreeStorage<K, V> {}

// SAFETY: Shared references to `TreeStorage<K, V>` only expose shared references to `K` and `V`.
unsafe impl<K: Sync, V: Sync> Sync for TreeStorage<K, V> {}

impl<K, V> Drop for TreeStorage<K, V> {
    fn drop(&mut self) {
        self.clear();
    }
}

/// Resolved `(front_leaf, front_index, back_leaf, back_index)` range cursor endpoints.
pub(crate) type RangeEndpoints<'a, K, V> = (LeafReference<'a, K, V>, usize, LeafReference<'a, K, V>, usize);

impl<K, V> TreeStorage<K, V> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self::from_parts(None, None, None, 0, 0)
    }

    #[inline]
    pub(super) const fn from_parts(
        root: Option<NodePointer<K, V>>,
        first_leaf: Option<LeafPointer<K, V>>,
        last_leaf: Option<LeafPointer<K, V>>,
        length: usize,
        height: usize,
    ) -> Self {
        Self {
            root,
            first_leaf,
            last_leaf,
            length,
            height,
            #[cfg(feature = "delete_profile")]
            delete_profile: crate::map::DeleteProfile {
                leaf_rebalance_checks: 0,
                leaf_borrow_right: 0,
                leaf_borrow_left: 0,
                leaf_merges: 0,
                branch_rebalance_checks: 0,
                branch_rotate_right: 0,
                branch_rotate_left: 0,
                branch_merges: 0,
                root_collapses: 0,
            },
        }
    }

    #[inline]
    pub(crate) fn length(&self) -> usize {
        self.length
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.length == 0
    }

    #[inline]
    pub(crate) fn height(&self) -> usize {
        self.height
    }

    pub(crate) fn clear(&mut self) {
        let root = self.root.take();
        self.first_leaf = None;
        self.last_leaf = None;
        self.length = 0;
        self.height = 0;
        if let Some(root_pointer) = root {
            // SAFETY: `self` uniquely owns `root_pointer`, and all tree pointers have been cleared
            // above so the tree remains valid even if a key/value `Drop` panics.
            unsafe {
                root_pointer.drop_subtree();
            }
        }
    }

    /// Returns a shared handle to the root node, if the tree is non-empty.
    #[inline]
    pub(crate) fn root(&self) -> Option<NodeReference<'_, K, V>> {
        self.root.map(NodeReference::from_raw)
    }

    /// Descends from `root` through `self.height` `BranchNode`s to the `LeafNode` that contains
    /// (or would contain) `target`, and searches its keys.
    ///
    /// Uses the known `self.height` to avoid loading `BranchHeader::height` and dispatching
    /// on `NodePointer` enum tags on every level of descent.
    #[inline]
    pub(crate) fn search_leaf<Q>(
        &self,
        target: &Q,
    ) -> Option<(LeafReference<'_, K, V>, Result<usize, usize>)>
    where
        K: Borrow<Q> + Ord,
        Q: Ord + ?Sized,
    {
        let mut raw = self.root?.to_erased();
        for _ in 0..self.height {
            let branch = BranchPointer::<K, V>::from_erased(raw);
            // SAFETY: The first `self.height` nodes along any root-to-leaf path are valid `BranchNode`s.
            raw = unsafe {
                let child_index = BranchNode::child_index_for(branch, target);
                debug_assert!(child_index <= BranchNode::length(branch));
                *branch.children_pointer().add(child_index)
            };
        }
        let leaf = LeafReference::from_raw(LeafPointer::from_erased(raw));
        Some((leaf, leaf.search(target)))
    }

    /// Returns a shared handle to the leftmost `LeafNode`, if non-empty.
    #[inline]
    pub(crate) fn first_leaf(&self) -> Option<LeafReference<'_, K, V>> {
        self.first_leaf.map(LeafReference::from_raw)
    }

    /// Returns a shared handle to the rightmost `LeafNode`, if non-empty.
    #[inline]
    pub(crate) fn last_leaf(&self) -> Option<LeafReference<'_, K, V>> {
        self.last_leaf.map(LeafReference::from_raw)
    }

    /// Returns an exclusive handle to the leftmost `LeafNode`, if non-empty.
    #[inline]
    pub(crate) fn first_mutable_leaf(&mut self) -> Option<MutableLeaf<'_, K, V>> {
        let leaf = self.first_leaf?;
        Some(MutableLeaf::from_raw(self, leaf))
    }

    /// Returns an exclusive handle to the rightmost `LeafNode`, if non-empty.
    #[inline]
    pub(crate) fn last_mutable_leaf(&mut self) -> Option<MutableLeaf<'_, K, V>> {
        let leaf = self.last_leaf?;
        Some(MutableLeaf::from_raw(self, leaf))
    }

    /// Allocates the initial root `LeafNode` for an empty tree and inserts the first `(key, value)`.
    ///
    /// Panics (in debug) if the tree is not empty.
    pub(crate) fn insert_first_entry(&mut self, key: K, value: V) -> (MutableLeaf<'_, K, V>, usize) {
        debug_assert!(self.root.is_none());
        let leaf = LeafNode::allocate::<K, V>();
        // SAFETY: `leaf` was just allocated and is uniquely owned.
        unsafe {
            LeafNode::insert_at(leaf, 0, key, value);
        }
        self.root = Some(NodePointer::Leaf(leaf));
        self.first_leaf = Some(leaf);
        self.last_leaf = Some(leaf);
        self.length = 1;
        self.height = 0;
        (MutableLeaf::from_raw(self, leaf), 0)
    }

    /// Resolves a leaf using a read-only search closure and upgrades it to an exclusive `MutableLeaf`.
    ///
    /// The higher-ranked lifetime `for<'s>` statically proves the returned `LeafReference<'s>`
    /// came from `self` and cannot belong to any other tree.
    #[inline]
    pub(crate) fn mutable_leaf_with<F, T>(&mut self, find: F) -> Option<(MutableLeaf<'_, K, V>, T)>
    where
        F: for<'s> FnOnce(&'s TreeStorage<K, V>) -> Option<(LeafReference<'s, K, V>, T)>,
    {
        let (leaf, extra) = {
            let (leaf_reference, extra) = find(self)?;
            (leaf_reference.as_raw(), extra)
        };
        Some((MutableLeaf::from_raw(self, leaf), extra))
    }

    /// Returns a shared bidirectional cursor over all entries.
    #[inline]
    pub(crate) fn full_cursor(&self) -> LeafCursor<'_, K, V> {
        LeafCursor::from_storage(self)
    }

    /// Returns a mutable bidirectional cursor over all entries.
    #[inline]
    pub(crate) fn full_mutable_cursor(&mut self) -> MutableLeafCursor<'_, K, V> {
        MutableLeafCursor::from_storage(self)
    }

    /// Resolves range endpoints with a read-only closure and constructs a shared cursor.
    #[inline]
    pub(crate) fn cursor_with<'a, F>(&'a self, resolve: F) -> LeafCursor<'a, K, V>
    where
        F: FnOnce(&'a TreeStorage<K, V>) -> Option<RangeEndpoints<'a, K, V>>,
    {
        match resolve(self) {
            Some((front_leaf, front_index, back_leaf, back_index)) => LeafCursor::from_endpoints(
                front_leaf.as_raw(),
                front_index,
                back_leaf.as_raw(),
                back_index,
            ),
            None => LeafCursor::empty(),
        }
    }

    /// Resolves range endpoints with a read-only closure and constructs a mutable cursor.
    ///
    /// The higher-ranked lifetime `for<'s>` statically proves both `LeafReference<'s>` endpoints
    /// belong to `self`.
    #[inline]
    pub(crate) fn mutable_cursor_with<F>(&mut self, resolve: F) -> MutableLeafCursor<'_, K, V>
    where
        F: for<'s> FnOnce(&'s TreeStorage<K, V>) -> Option<RangeEndpoints<'s, K, V>>,
    {
        let endpoints = resolve(self).map(|(front_leaf, front_index, back_leaf, back_index)| {
            (
                front_leaf.as_raw(),
                front_index,
                back_leaf.as_raw(),
                back_index,
            )
        });
        match endpoints {
            Some((front_leaf, front_index, back_leaf, back_index)) => {
                MutableLeafCursor::from_endpoints(front_leaf, front_index, back_leaf, back_index)
            }
            None => MutableLeafCursor::empty(),
        }
    }

    /// Consumes `self`, frees all `BranchNode`s upfront (panic-safely), and returns an owning
    /// cursor over the doubly-linked `LeafNode` chain.
    pub(crate) fn into_owned_cursor(mut self) -> OwnedLeafCursor<K, V> {
        let root = self.root.take();
        let first_leaf = self.first_leaf.take();
        let last_leaf = self.last_leaf.take();
        let length = self.length;
        self.length = 0;
        self.height = 0;

        let cursor = OwnedLeafCursor::from_parts(first_leaf, last_leaf, length);

        if let Some(root_pointer) = root {
            // SAFETY: `root_pointer` is uniquely owned; `free_branches_only` leaves all leaves intact.
            unsafe {
                root_pointer.free_branches_only();
            }
        }

        cursor
    }
}

impl<K: Clone, V: Clone> Clone for TreeStorage<K, V> {
    fn clone(&self) -> Self {
        let mut builder = BulkBuilder::new();
        let mut cursor = self.full_cursor();
        while let Some((key, value)) = cursor.next_front() {
            builder.push_ascending(key.clone(), value.clone());
        }
        builder.finish()
    }
}
