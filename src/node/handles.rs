//! Safe, zero-cost lifetime-bound node handles (`LeafRef`, `BranchRef`, `NodeRef`, `LeafMut`)
//! encapsulating all raw pointer dereferences.

use core::cmp::Ordering;
use core::marker::PhantomData;

use super::TreeStorage;
use super::raw::{BranchNode, BranchPtr, LeafNode, LeafPtr, NodePtr, leaf_min};

/// Opaque identity token for comparing node addresses in invariant checks without exposing
/// raw pointers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct NodeId(usize);

/// Maximum B+ tree height tracked inline on the stack (even at min fan-out 3, 3^48 > 2^76).
pub(super) const MAX_PATH_DEPTH: usize = 48;

/// Shared read-only handle to a `LeafNode`, lifetime-bound to `&'a TreeStorage<K, V>`.
pub(crate) struct LeafRef<'a, K, V> {
    ptr: LeafPtr<K, V>,
    _marker: PhantomData<&'a (K, V)>,
}

impl<K, V> Clone for LeafRef<'_, K, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for LeafRef<'_, K, V> {}

impl<'a, K, V> LeafRef<'a, K, V> {
    #[inline]
    pub(super) fn from_raw(ptr: LeafPtr<K, V>) -> Self {
        Self {
            ptr,
            _marker: PhantomData,
        }
    }

    #[inline]
    pub(super) fn as_raw(self) -> LeafPtr<K, V> {
        self.ptr
    }

    #[inline]
    pub(crate) fn id(self) -> NodeId {
        NodeId(self.ptr.addr())
    }

    #[inline]
    pub(crate) fn len(self) -> usize {
        // SAFETY: `self.ptr` is valid for `'a`.
        unsafe { LeafNode::len(self.ptr) }
    }

    #[inline]
    pub(crate) fn keys(self) -> &'a [K] {
        // SAFETY: `self.ptr` is valid for `'a`.
        unsafe { LeafNode::keys(self.ptr) }
    }

    #[inline]
    pub(crate) fn key_at(self, idx: usize) -> &'a K {
        // SAFETY: `self.ptr` is valid for `'a`.
        unsafe { LeafNode::key_at(self.ptr, idx) }
    }

    #[inline]
    pub(crate) fn val_at(self, idx: usize) -> &'a V {
        // SAFETY: `self.ptr` is valid for `'a`.
        unsafe { LeafNode::val_at(self.ptr, idx) }
    }

    #[inline]
    pub(crate) fn kv_at(self, idx: usize) -> (&'a K, &'a V) {
        // SAFETY: `self.ptr` is valid for `'a`.
        unsafe { LeafNode::kv_at(self.ptr, idx) }
    }

    #[inline]
    pub(crate) fn next(self) -> Option<LeafRef<'a, K, V>> {
        // SAFETY: `self.ptr` is valid for `'a`.
        unsafe { LeafNode::next(self.ptr).map(LeafRef::from_raw) }
    }

    #[inline]
    pub(crate) fn prev(self) -> Option<LeafRef<'a, K, V>> {
        // SAFETY: `self.ptr` is valid for `'a`.
        unsafe { LeafNode::prev(self.ptr).map(LeafRef::from_raw) }
    }

    #[inline]
    pub(crate) fn prev_id(self) -> Option<NodeId> {
        self.prev().map(LeafRef::id)
    }

    #[inline]
    pub(crate) fn next_id(self) -> Option<NodeId> {
        self.next().map(LeafRef::id)
    }
}

/// Shared read-only handle to a `BranchNode`, lifetime-bound to `&'a TreeStorage<K, V>`.
pub(crate) struct BranchRef<'a, K, V> {
    ptr: BranchPtr<K, V>,
    _marker: PhantomData<&'a (K, V)>,
}

impl<K, V> Clone for BranchRef<'_, K, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for BranchRef<'_, K, V> {}

impl<'a, K, V> BranchRef<'a, K, V> {
    #[inline]
    pub(super) fn from_raw(ptr: BranchPtr<K, V>) -> Self {
        Self {
            ptr,
            _marker: PhantomData,
        }
    }

    #[inline]
    pub(crate) fn height(self) -> usize {
        // SAFETY: `self.ptr` is valid for `'a`.
        unsafe { BranchNode::height(self.ptr) }
    }

    #[inline]
    pub(crate) fn keys(self) -> &'a [K] {
        // SAFETY: `self.ptr` is valid for `'a`.
        unsafe { BranchNode::keys(self.ptr) }
    }

    #[inline]
    pub(crate) fn child_at(self, idx: usize) -> NodeRef<'a, K, V> {
        // SAFETY: `self.ptr` is valid for `'a`.
        let child = unsafe { BranchNode::child_at(self.ptr, idx) };
        NodeRef::from_raw(child)
    }
}

/// Shared handle to either a `LeafNode` or a `BranchNode`.
pub(crate) enum NodeRef<'a, K, V> {
    Leaf(LeafRef<'a, K, V>),
    Branch(BranchRef<'a, K, V>),
}

impl<K, V> Clone for NodeRef<'_, K, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for NodeRef<'_, K, V> {}

impl<'a, K, V> NodeRef<'a, K, V> {
    #[inline]
    pub(super) fn from_raw(ptr: NodePtr<K, V>) -> Self {
        match ptr {
            NodePtr::Leaf(p) => NodeRef::Leaf(LeafRef::from_raw(p)),
            NodePtr::Branch(p) => NodeRef::Branch(BranchRef::from_raw(p)),
        }
    }
}

/// Exclusive mutable handle to a `LeafNode` inside `&'a mut TreeStorage<K, V>`.
///
/// `!Copy`: statically enforces exclusive access to the entire tree while active.
pub(crate) struct LeafMut<'a, K, V> {
    storage: &'a mut TreeStorage<K, V>,
    ptr: LeafPtr<K, V>,
}

/// Strategy for re-locating an `OccupiedEntry` during recursive removal if its leaf underflows,
/// preserving `std::collections::btree_map::OccupiedEntry::remove` without a `K: Ord` bound.
pub(crate) enum RemoveMode<K> {
    First,
    Last,
    ByCmp(fn(&K, &K) -> Ordering),
}

/// Successful in-place removal result: removed `(K, V)` and immediate successor slot if any.
pub(crate) type RemovedInPlace<'a, K, V> = ((K, V), Option<(LeafMut<'a, K, V>, usize)>);

impl<'a, K, V> LeafMut<'a, K, V> {
    #[inline]
    pub(super) fn from_raw(storage: &'a mut TreeStorage<K, V>, ptr: LeafPtr<K, V>) -> Self {
        Self { storage, ptr }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        // SAFETY: Exclusive access via `self.storage`.
        unsafe { LeafNode::len(self.ptr) }
    }

    #[inline]
    pub(crate) fn key_at(&self, idx: usize) -> &K {
        // SAFETY: Exclusive access via `self.storage`.
        unsafe { LeafNode::key_at(self.ptr, idx) }
    }

    #[inline]
    pub(crate) fn val_at(&self, idx: usize) -> &V {
        // SAFETY: Exclusive access via `self.storage`.
        unsafe { LeafNode::val_at(self.ptr, idx) }
    }

    #[inline]
    pub(crate) fn val_mut_at(&mut self, idx: usize) -> &mut V {
        // SAFETY: `&mut self` grants exclusive access to `self.ptr`.
        unsafe { LeafNode::val_mut_at(self.ptr, idx) }
    }

    #[inline]
    pub(crate) fn kv_mut_at(&mut self, idx: usize) -> (&K, &mut V) {
        // SAFETY: `&mut self` grants exclusive access; `keys`/`vals` are disjoint regions.
        unsafe { LeafNode::kv_mut_at(self.ptr, idx) }
    }

    #[inline]
    pub(crate) fn into_val_mut(self, idx: usize) -> &'a mut V {
        // SAFETY: Consumes `self`, transferring `&'a mut` borrow of `self.storage` to slot `idx`.
        unsafe { LeafNode::val_mut_at(self.ptr, idx) }
    }

    #[inline]
    pub(crate) fn replace_val(&mut self, idx: usize, val: V) -> V {
        // SAFETY: `&mut self` grants exclusive access to `self.ptr`.
        unsafe { LeafNode::replace_val(self.ptr, idx, val) }
    }

    /// Advances `(self, idx)` to the next entry in the leaf chain, or returns `None` at the end.
    #[inline]
    pub(crate) fn advance_slot(self, idx: usize) -> Option<(Self, usize)> {
        let len = self.len();
        if idx + 1 < len {
            Some((self, idx + 1))
        } else {
            // SAFETY: `self.ptr` is valid in `self.storage`.
            let next = unsafe { LeafNode::next(self.ptr) }?;
            Some((LeafMut::from_raw(self.storage, next), 0))
        }
    }

    /// Inserts a vacant `(key, value)` at `idx`: O(1) in-place when this leaf has room,
    /// or recursive top-down split propagation through `self.storage` when full.
    #[inline]
    pub(crate) fn insert_vacant(self, idx: usize, key: K, value: V) -> (Self, usize)
    where
        K: Ord + Clone,
    {
        // SAFETY: Exclusive access via `self.storage`.
        if !unsafe { LeafNode::is_full(self.ptr) } {
            // SAFETY: Leaf has room and is exclusively accessible via `self.storage`.
            unsafe {
                LeafNode::insert_at(self.ptr, idx, key, value);
            }
            self.storage.len += 1;
            (self, idx)
        } else {
            self.storage.insert_vacant(key, value)
        }
    }

    /// Removes the entry at `idx`: O(1) in-place when this leaf will not underflow, or recursive
    /// rebalancing via `mode` on underflow (used by `OccupiedEntry::remove_entry`).
    pub(crate) fn remove_entry(self, idx: usize, mode: RemoveMode<K>) -> (K, V)
    where
        K: Clone,
    {
        match self.try_remove_no_underflow(idx) {
            Ok((kv, _)) => kv,
            Err(leaf) => match mode {
                RemoveMode::First => leaf.storage.pop_first().expect("occupied entry exists"),
                RemoveMode::Last => leaf.storage.pop_last().expect("occupied entry exists"),
                RemoveMode::ByCmp(cmp) => {
                    let target = leaf.key_at(idx).clone();
                    leaf.storage
                        .remove_by_cmp(|k| cmp(k, &target))
                        .expect("occupied entry exists")
                }
            },
        }
    }

    /// Removes the entry at `idx` and returns both `(K, V)` and the immediate successor slot:
    /// O(1) in-place when this leaf will not underflow, or recursive rebalancing on underflow
    /// (used by `ExtractIf::next`).
    pub(crate) fn remove_with_next(self, idx: usize) -> RemovedInPlace<'a, K, V>
    where
        K: Ord + Clone,
    {
        match self.try_remove_no_underflow(idx) {
            Ok(res) => res,
            Err(leaf) => {
                let target = leaf.key_at(idx).clone();
                leaf.storage
                    .remove_with_next(|k| k.cmp(&target))
                    .expect("extract_if target exists")
            }
        }
    }

    /// Removes the entry at `idx` in O(1) without touching any ancestors when doing so cannot
    /// underflow a non-root leaf (`height == 0` or `len > leaf_min`).
    ///
    /// Returns `Ok((kv, successor_slot))` if removed in place, or `Err(self)` untouched if
    /// removing would underflow a non-root leaf and requires a recursive rebalance.
    fn try_remove_no_underflow(self, idx: usize) -> Result<RemovedInPlace<'a, K, V>, Self> {
        let len = self.len();
        if self.storage.height > 0 && len <= leaf_min::<K, V>() {
            return Err(self);
        }

        // SAFETY: Exclusive access via `self.storage`.
        let (kv, new_len) = unsafe {
            let kv = LeafNode::remove_at(self.ptr, idx);
            (kv, LeafNode::len(self.ptr))
        };
        self.storage.len -= 1;

        if self.storage.height == 0 {
            let next = if new_len == 0 {
                self.storage.root = None;
                self.storage.first_leaf = None;
                self.storage.last_leaf = None;
                // SAFETY: `self.ptr` is empty and no longer referenced anywhere.
                unsafe {
                    LeafNode::dealloc(self.ptr);
                }
                None
            } else if idx < new_len {
                Some((self, idx))
            } else {
                None
            };
            Ok((kv, next))
        } else {
            #[cfg(feature = "delete_profile")]
            {
                self.storage.delete_profile.leaf_rebalance_checks += 1;
            }
            let next = if idx < new_len {
                Some((self, idx))
            } else {
                // SAFETY: `self.ptr` is valid in `self.storage`.
                unsafe { LeafNode::next(self.ptr) }
                    .map(|n| (LeafMut::from_raw(self.storage, n), 0))
            };
            Ok((kv, next))
        }
    }
}
