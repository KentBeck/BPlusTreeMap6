//! Safe, zero-cost lifetime-bound node handles (`LeafReference`, `BranchReference`,
//! `NodeReference`, `MutableLeaf`) encapsulating all raw pointer dereferences.

use core::borrow::Borrow;
use core::cmp::Ordering;
use core::marker::PhantomData;

use super::TreeStorage;
use super::raw::{BranchNode, BranchPointer, LeafNode, LeafPointer, NodePointer, leaf_minimum};

/// Opaque identity token for comparing node addresses in invariant checks without exposing
/// raw pointers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct NodeIdentity(usize);

/// Maximum B+ tree height tracked inline on the stack (even at min fan-out 3, 3^48 > 2^76).
pub(super) const MAXIMUM_PATH_DEPTH: usize = 48;

/// Shared read-only handle to a `LeafNode`, lifetime-bound to `&'a TreeStorage<K, V>`.
pub(crate) struct LeafReference<'a, K, V> {
    leaf: LeafPointer<K, V>,
    _marker: PhantomData<&'a (K, V)>,
}

impl<K, V> Clone for LeafReference<'_, K, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for LeafReference<'_, K, V> {}

impl<'a, K, V> LeafReference<'a, K, V> {
    #[inline]
    pub(super) fn from_raw(leaf: LeafPointer<K, V>) -> Self {
        Self {
            leaf,
            _marker: PhantomData,
        }
    }

    #[inline]
    pub(super) fn as_raw(self) -> LeafPointer<K, V> {
        self.leaf
    }

    #[inline]
    pub(crate) fn identity(self) -> NodeIdentity {
        NodeIdentity(self.leaf.address())
    }

    #[inline]
    pub(crate) fn length(self) -> usize {
        // SAFETY: `self.leaf` is valid for `'a`.
        unsafe { LeafNode::length(self.leaf) }
    }

    #[inline]
    pub(crate) fn keys(self) -> &'a [K] {
        // SAFETY: `self.leaf` is valid for `'a`.
        unsafe { LeafNode::keys(self.leaf) }
    }

    /// Searches this leaf's sorted keys for `target` using `Ord::cmp`.
    #[inline]
    pub(crate) fn search<Q>(self, target: &Q) -> Result<usize, usize>
    where
        K: Borrow<Q> + Ord,
        Q: Ord + ?Sized,
    {
        // SAFETY: `self.leaf` is valid for `'a`.
        unsafe { LeafNode::search(self.leaf, target) }
    }

    #[inline]
    pub(crate) fn key_at(self, index: usize) -> &'a K {
        // SAFETY: `self.leaf` is valid for `'a`.
        unsafe { LeafNode::key_at(self.leaf, index) }
    }

    #[inline]
    pub(crate) fn value_at(self, index: usize) -> &'a V {
        // SAFETY: `self.leaf` is valid for `'a`.
        unsafe { LeafNode::value_at(self.leaf, index) }
    }

    #[inline]
    pub(crate) fn entry_at(self, index: usize) -> (&'a K, &'a V) {
        // SAFETY: `self.leaf` is valid for `'a`.
        unsafe { LeafNode::entry_at(self.leaf, index) }
    }

    #[inline]
    pub(crate) fn next(self) -> Option<LeafReference<'a, K, V>> {
        // SAFETY: `self.leaf` is valid for `'a`.
        unsafe { LeafNode::next(self.leaf).map(LeafReference::from_raw) }
    }

    #[inline]
    pub(crate) fn previous(self) -> Option<LeafReference<'a, K, V>> {
        // SAFETY: `self.leaf` is valid for `'a`.
        unsafe { LeafNode::previous(self.leaf).map(LeafReference::from_raw) }
    }

    #[inline]
    pub(crate) fn previous_identity(self) -> Option<NodeIdentity> {
        self.previous().map(LeafReference::identity)
    }

    #[inline]
    pub(crate) fn next_identity(self) -> Option<NodeIdentity> {
        self.next().map(LeafReference::identity)
    }
}

/// Shared read-only handle to a `BranchNode`, lifetime-bound to `&'a TreeStorage<K, V>`.
pub(crate) struct BranchReference<'a, K, V> {
    branch: BranchPointer<K, V>,
    _marker: PhantomData<&'a (K, V)>,
}

impl<K, V> Clone for BranchReference<'_, K, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for BranchReference<'_, K, V> {}

impl<'a, K, V> BranchReference<'a, K, V> {
    #[inline]
    pub(super) fn from_raw(branch: BranchPointer<K, V>) -> Self {
        Self {
            branch,
            _marker: PhantomData,
        }
    }

    #[inline]
    pub(crate) fn height(self) -> usize {
        // SAFETY: `self.branch` is valid for `'a`.
        unsafe { BranchNode::height(self.branch) }
    }

    #[inline]
    pub(crate) fn keys(self) -> &'a [K] {
        // SAFETY: `self.branch` is valid for `'a`.
        unsafe { BranchNode::keys(self.branch) }
    }

    #[inline]
    pub(crate) fn child_at(self, index: usize) -> NodeReference<'a, K, V> {
        // SAFETY: `self.branch` is valid for `'a`.
        let child = unsafe { BranchNode::child_at(self.branch, index) };
        NodeReference::from_raw(child)
    }
}

/// Shared handle to either a `LeafNode` or a `BranchNode`.
pub(crate) enum NodeReference<'a, K, V> {
    Leaf(LeafReference<'a, K, V>),
    Branch(BranchReference<'a, K, V>),
}

impl<K, V> Clone for NodeReference<'_, K, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for NodeReference<'_, K, V> {}

impl<'a, K, V> NodeReference<'a, K, V> {
    #[inline]
    pub(super) fn from_raw(node: NodePointer<K, V>) -> Self {
        match node {
            NodePointer::Leaf(leaf) => NodeReference::Leaf(LeafReference::from_raw(leaf)),
            NodePointer::Branch(branch) => NodeReference::Branch(BranchReference::from_raw(branch)),
        }
    }
}

/// Exclusive mutable handle to a `LeafNode` inside `&'a mut TreeStorage<K, V>`.
///
/// `!Copy`: statically enforces exclusive access to the entire tree while active.
pub(crate) struct MutableLeaf<'a, K, V> {
    storage: &'a mut TreeStorage<K, V>,
    leaf: LeafPointer<K, V>,
}

/// Strategy for re-locating an `OccupiedEntry` during recursive removal if its leaf underflows,
/// preserving `std::collections::btree_map::OccupiedEntry::remove` without a `K: Ord` bound.
pub(crate) enum RemoveMode<K> {
    First,
    Last,
    ByComparator(fn(&K, &K) -> Ordering),
}

/// Successful in-place removal result: removed `(K, V)` and immediate successor slot if any.
pub(crate) type RemovedInPlace<'a, K, V> = ((K, V), Option<(MutableLeaf<'a, K, V>, usize)>);

impl<'a, K, V> MutableLeaf<'a, K, V> {
    #[inline]
    pub(super) fn from_raw(storage: &'a mut TreeStorage<K, V>, leaf: LeafPointer<K, V>) -> Self {
        Self { storage, leaf }
    }

    #[inline]
    pub(crate) fn length(&self) -> usize {
        // SAFETY: Exclusive access via `self.storage`.
        unsafe { LeafNode::length(self.leaf) }
    }

    #[inline]
    pub(crate) fn key_at(&self, index: usize) -> &K {
        // SAFETY: Exclusive access via `self.storage`.
        unsafe { LeafNode::key_at(self.leaf, index) }
    }

    #[inline]
    pub(crate) fn value_at(&self, index: usize) -> &V {
        // SAFETY: Exclusive access via `self.storage`.
        unsafe { LeafNode::value_at(self.leaf, index) }
    }

    #[inline]
    pub(crate) fn mutable_value_at(&mut self, index: usize) -> &mut V {
        // SAFETY: `&mut self` grants exclusive access to `self.leaf`.
        unsafe { LeafNode::mutable_value_at(self.leaf, index) }
    }

    #[inline]
    pub(crate) fn mutable_entry_at(&mut self, index: usize) -> (&K, &mut V) {
        // SAFETY: `&mut self` grants exclusive access; `keys`/`values` are disjoint regions.
        unsafe { LeafNode::mutable_entry_at(self.leaf, index) }
    }

    #[inline]
    pub(crate) fn into_mutable_value(self, index: usize) -> &'a mut V {
        // SAFETY: Consumes `self`, transferring `&'a mut` borrow of `self.storage` to slot `index`.
        unsafe { LeafNode::mutable_value_at(self.leaf, index) }
    }

    #[inline]
    pub(crate) fn replace_value(&mut self, index: usize, value: V) -> V {
        // SAFETY: `&mut self` grants exclusive access to `self.leaf`.
        unsafe { LeafNode::replace_value(self.leaf, index, value) }
    }

    /// Advances `(self, index)` to the next entry in the leaf chain, or returns `None` at the end.
    #[inline]
    pub(crate) fn advance_slot(self, index: usize) -> Option<(Self, usize)> {
        let length = self.length();
        if index + 1 < length {
            Some((self, index + 1))
        } else {
            // SAFETY: `self.leaf` is valid in `self.storage`.
            let next = unsafe { LeafNode::next(self.leaf) }?;
            Some((MutableLeaf::from_raw(self.storage, next), 0))
        }
    }

    /// Inserts a vacant `(key, value)` at `index`: O(1) in-place when this leaf has room,
    /// or recursive top-down split propagation through `self.storage` when full.
    #[inline]
    pub(crate) fn insert_vacant(self, index: usize, key: K, value: V) -> (Self, usize)
    where
        K: Ord + Clone,
    {
        // SAFETY: Exclusive access via `self.storage`.
        if !unsafe { LeafNode::is_full(self.leaf) } {
            // SAFETY: Leaf has room and is exclusively accessible via `self.storage`.
            unsafe {
                LeafNode::insert_at(self.leaf, index, key, value);
            }
            self.storage.length += 1;
            (self, index)
        } else {
            self.storage.insert_vacant(key, value)
        }
    }

    /// Removes the entry at `index`: O(1) in-place when this leaf will not underflow, or recursive
    /// rebalancing via `mode` on underflow (used by `OccupiedEntry::remove_entry`).
    pub(crate) fn remove_entry(self, index: usize, mode: RemoveMode<K>) -> (K, V)
    where
        K: Clone,
    {
        match self.try_remove_no_underflow(index) {
            Ok((entry, _)) => entry,
            Err(leaf) => match mode {
                RemoveMode::First => leaf.storage.pop_first().expect("occupied entry exists"),
                RemoveMode::Last => leaf.storage.pop_last().expect("occupied entry exists"),
                RemoveMode::ByComparator(compare) => {
                    let target = leaf.key_at(index).clone();
                    leaf.storage
                        .remove_by_comparator(|key| compare(key, &target))
                        .expect("occupied entry exists")
                }
            },
        }
    }

    /// Removes the entry at `index` and returns both `(K, V)` and the immediate successor slot:
    /// O(1) in-place when this leaf will not underflow, or recursive rebalancing on underflow
    /// (used by `ExtractIf::next`).
    pub(crate) fn remove_with_next(self, index: usize) -> RemovedInPlace<'a, K, V>
    where
        K: Ord + Clone,
    {
        match self.try_remove_no_underflow(index) {
            Ok(removed) => removed,
            Err(leaf) => {
                let target = leaf.key_at(index).clone();
                leaf.storage
                    .remove_with_next(|key| key.cmp(&target))
                    .expect("extract_if target exists")
            }
        }
    }

    /// Removes the entry at `index` in O(1) without touching any ancestors when doing so cannot
    /// underflow a non-root leaf (`height == 0` or `length > leaf_minimum`).
    ///
    /// Returns `Ok((entry, successor_slot))` if removed in place, or `Err(self)` untouched if
    /// removing would underflow a non-root leaf and requires a recursive rebalance.
    fn try_remove_no_underflow(self, index: usize) -> Result<RemovedInPlace<'a, K, V>, Self> {
        let length = self.length();
        if self.storage.height > 0 && length <= leaf_minimum::<K, V>() {
            return Err(self);
        }

        // SAFETY: Exclusive access via `self.storage`.
        let (entry, new_length) = unsafe {
            let entry = LeafNode::remove_at(self.leaf, index);
            (entry, LeafNode::length(self.leaf))
        };
        self.storage.length -= 1;

        if self.storage.height == 0 {
            let next = if new_length == 0 {
                self.storage.root = None;
                self.storage.first_leaf = None;
                self.storage.last_leaf = None;
                // SAFETY: `self.leaf` is empty and no longer referenced anywhere.
                unsafe {
                    LeafNode::deallocate(self.leaf);
                }
                None
            } else if index < new_length {
                Some((self, index))
            } else {
                None
            };
            Ok((entry, next))
        } else {
            #[cfg(feature = "delete_profile")]
            {
                self.storage.delete_profile.leaf_rebalance_checks += 1;
            }
            let next = if index < new_length {
                Some((self, index))
            } else {
                // SAFETY: `self.leaf` is valid in `self.storage`.
                unsafe { LeafNode::next(self.leaf) }
                    .map(|next_leaf| (MutableLeaf::from_raw(self.storage, next_leaf), 0))
            };
            Ok((entry, next))
        }
    }
}
