//! Localized `unsafe` trust boundary for all B+ tree node memory, handles, and cursors.
//!
//! Every other module in this crate is `#[forbid(unsafe_code)]` and interacts with tree
//! nodes exclusively through the lifetime-checked handles and cursors exposed here.

mod bulk;
pub(crate) mod cursor;
pub(crate) mod handles;
mod mutate;
mod raw;

pub(crate) use bulk::{BulkBuilder, join_trees, split_off_storage};

pub(crate) use cursor::{LeafCursor, LeafCursorMut, OwnedLeafCursor};
pub(crate) use handles::{LeafMut, LeafRef, NodeRef};
pub(crate) use mutate::{
    insert_storage, insert_vacant_storage, pop_first_storage, pop_last_storage,
    remove_storage_by_cmp, remove_with_next_storage,
};
pub(crate) use raw::{branch_cap, branch_min, leaf_cap, leaf_min};

use raw::{BranchNode, BranchPtr, LeafNode, LeafPtr, NodePtr};

/// Owning container for a B+ tree's raw node allocations.
///
/// Owns all `LeafNode` and `BranchNode` heap allocations, implements `Drop`, `Clone`,
/// `Send`, and `Sync`, and hands out lifetime-checked safe handles to the rest of the crate.
pub(crate) struct TreeStorage<K, V> {
    pub(super) root: Option<NodePtr<K, V>>,
    pub(super) first_leaf: Option<LeafPtr<K, V>>,
    pub(super) last_leaf: Option<LeafPtr<K, V>>,
    pub(super) len: usize,
    pub(super) height: usize,
    #[cfg(feature = "delete_profile")]
    pub(crate) delete_profile: crate::remove::DeleteProfile,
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

impl<K, V> TreeStorage<K, V> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self::from_parts(None, None, None, 0, 0)
    }

    #[inline]
    pub(super) const fn from_parts(
        root: Option<NodePtr<K, V>>,
        first_leaf: Option<LeafPtr<K, V>>,
        last_leaf: Option<LeafPtr<K, V>>,
        len: usize,
        height: usize,
    ) -> Self {
        Self {
            root,
            first_leaf,
            last_leaf,
            len,
            height,
            #[cfg(feature = "delete_profile")]
            delete_profile: crate::remove::DeleteProfile {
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
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub(crate) fn height(&self) -> usize {
        self.height
    }

    pub(crate) fn clear(&mut self) {
        let root = self.root.take();
        self.first_leaf = None;
        self.last_leaf = None;
        self.len = 0;
        self.height = 0;
        if let Some(root_ptr) = root {
            // SAFETY: `self` uniquely owns `root_ptr`, and all tree pointers have been cleared
            // above so the tree remains valid even if a key/value `Drop` panics.
            unsafe {
                root_ptr.drop_subtree();
            }
        }
    }

    /// Returns a shared handle to the root node, if the tree is non-empty.
    #[inline]
    pub(crate) fn root(&self) -> Option<NodeRef<'_, K, V>> {
        self.root.map(NodeRef::from_raw)
    }

    /// Descends from `root` through `self.height` `BranchNode`s using `choose_child` to pick
    /// the child slot at each level, returning a shared handle to the target `LeafNode`.
    ///
    /// Uses the known `self.height` to avoid loading `BranchHeader::height` and dispatching
    /// on `NodePtr` enum tags on every level of descent.
    #[inline]
    pub(crate) fn descend_to_leaf<F>(&self, mut choose_child: F) -> Option<LeafRef<'_, K, V>>
    where
        F: FnMut(&[K]) -> usize,
    {
        let mut raw = self.root?.to_erased();
        for _ in 0..self.height {
            let branch = BranchPtr::<K, V>::from_erased(raw);
            // SAFETY: The first `self.height` nodes along any root-to-leaf path are valid `BranchNode`s.
            raw = unsafe {
                let child_idx = choose_child(BranchNode::keys(branch));
                debug_assert!(child_idx <= BranchNode::len(branch));
                *branch.children_ptr().add(child_idx)
            };
        }
        Some(LeafRef::from_raw(LeafPtr::from_erased(raw)))
    }

    /// Returns a shared handle to the leftmost `LeafNode`, if non-empty.
    #[inline]
    pub(crate) fn first_leaf(&self) -> Option<LeafRef<'_, K, V>> {
        self.first_leaf.map(LeafRef::from_raw)
    }

    /// Returns a shared handle to the rightmost `LeafNode`, if non-empty.
    #[inline]
    pub(crate) fn last_leaf(&self) -> Option<LeafRef<'_, K, V>> {
        self.last_leaf.map(LeafRef::from_raw)
    }

    /// Returns an exclusive handle to the leftmost `LeafNode`, if non-empty.
    #[inline]
    pub(crate) fn first_leaf_mut(&mut self) -> Option<LeafMut<'_, K, V>> {
        let ptr = self.first_leaf?;
        Some(LeafMut::from_raw(self, ptr))
    }

    /// Returns an exclusive handle to the rightmost `LeafNode`, if non-empty.
    #[inline]
    pub(crate) fn last_leaf_mut(&mut self) -> Option<LeafMut<'_, K, V>> {
        let ptr = self.last_leaf?;
        Some(LeafMut::from_raw(self, ptr))
    }

    /// Allocates the initial root `LeafNode` for an empty tree and inserts the first `(key, value)`.
    ///
    /// Panics (in debug) if the tree is not empty.
    pub(crate) fn insert_first_entry(&mut self, key: K, value: V) -> (LeafMut<'_, K, V>, usize) {
        debug_assert!(self.root.is_none());
        let leaf_ptr = LeafNode::alloc::<K, V>();
        // SAFETY: `leaf_ptr` was just allocated and is uniquely owned.
        unsafe {
            LeafNode::insert_at(leaf_ptr, 0, key, value);
        }
        self.root = Some(NodePtr::Leaf(leaf_ptr));
        self.first_leaf = Some(leaf_ptr);
        self.last_leaf = Some(leaf_ptr);
        self.len = 1;
        self.height = 0;
        (LeafMut::from_raw(self, leaf_ptr), 0)
    }

    /// Resolves a leaf using a read-only search closure and upgrades it to an exclusive `LeafMut`.
    ///
    /// The higher-ranked lifetime `for<'s>` statically proves the returned `LeafRef<'s>` came
    /// from `self` and cannot belong to any other tree.
    #[inline]
    pub(crate) fn leaf_mut_with<F, T>(&mut self, find: F) -> Option<(LeafMut<'_, K, V>, T)>
    where
        F: for<'s> FnOnce(&'s TreeStorage<K, V>) -> Option<(LeafRef<'s, K, V>, T)>,
    {
        let (leaf_ptr, extra) = {
            let (leaf_ref, extra) = find(self)?;
            (leaf_ref.as_raw(), extra)
        };
        Some((LeafMut::from_raw(self, leaf_ptr), extra))
    }

    /// Returns a shared bidirectional cursor over all entries.
    #[inline]
    pub(crate) fn full_cursor(&self) -> LeafCursor<'_, K, V> {
        LeafCursor::from_storage(self)
    }

    /// Returns a mutable bidirectional cursor over all entries.
    #[inline]
    pub(crate) fn full_cursor_mut(&mut self) -> LeafCursorMut<'_, K, V> {
        LeafCursorMut::from_storage(self)
    }

    /// Constructs a shared cursor from resolved `(front_leaf, front_idx, back_leaf, back_idx)`.
    #[inline]
    pub(crate) fn cursor_from_refs<'a>(
        &'a self,
        front: (LeafRef<'a, K, V>, usize),
        back: (LeafRef<'a, K, V>, usize),
    ) -> LeafCursor<'a, K, V> {
        LeafCursor::from_endpoints(front.0.as_raw(), front.1, back.0.as_raw(), back.1)
    }

    /// Resolves range endpoints with a read-only closure and constructs a mutable cursor.
    ///
    /// The higher-ranked lifetime `for<'s>` statically proves both `LeafRef<'s>` endpoints
    /// belong to `self`.
    #[inline]
    pub(crate) fn cursor_mut_with<F>(&mut self, resolve: F) -> LeafCursorMut<'_, K, V>
    where
        F: for<'s> FnOnce(
            &'s TreeStorage<K, V>,
        ) -> Option<(LeafRef<'s, K, V>, usize, LeafRef<'s, K, V>, usize)>,
    {
        let endpoints = resolve(self).map(|(fl, fi, bl, bi)| (fl.as_raw(), fi, bl.as_raw(), bi));
        match endpoints {
            Some((fl, fi, bl, bi)) => LeafCursorMut::from_endpoints(fl, fi, bl, bi),
            None => LeafCursorMut::empty(),
        }
    }

    /// Consumes `self`, frees all `BranchNode`s upfront (panic-safely), and returns an owning
    /// cursor over the doubly-linked `LeafNode` chain.
    pub(crate) fn into_owned_cursor(mut self) -> OwnedLeafCursor<K, V> {
        let root = self.root.take();
        let first_leaf = self.first_leaf.take();
        let last_leaf = self.last_leaf.take();
        let len = self.len;
        self.len = 0;
        self.height = 0;

        let cursor = OwnedLeafCursor::from_parts(first_leaf, last_leaf, len);

        if let Some(root_ptr) = root {
            // SAFETY: `root_ptr` is uniquely owned; `free_branches_only` leaves all leaves intact.
            unsafe {
                root_ptr.free_branches_only();
            }
        }

        cursor
    }
}

impl<K: Clone, V: Clone> Clone for TreeStorage<K, V> {
    fn clone(&self) -> Self {
        let Some(root) = self.root else {
            return Self::new();
        };
        let mut first_leaf = None;
        let mut last_leaf = None;
        // SAFETY: `root` is a valid tree owned by `self` for shared reads.
        let cloned_root = unsafe { root.clone_subtree(&mut first_leaf, &mut last_leaf) };
        Self::from_parts(Some(cloned_root), first_leaf, last_leaf, self.len, self.height)
    }

    fn clone_from(&mut self, source: &Self) {
        self.clear();
        if let Some(root) = source.root {
            let mut first_leaf = None;
            let mut last_leaf = None;
            // SAFETY: `root` is a valid tree owned by `source` for shared reads.
            let cloned_root = unsafe { root.clone_subtree(&mut first_leaf, &mut last_leaf) };
            self.root = Some(cloned_root);
            self.first_leaf = first_leaf;
            self.last_leaf = last_leaf;
            self.len = source.len;
            self.height = source.height;
        }
    }
}
