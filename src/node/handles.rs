//! Safe, zero-cost lifetime-bound node handles (`LeafRef`, `BranchRef`, `NodeRef`, `LeafMut`,
//! `SplitUp`, `UnderflowLeaf`, `BranchUnderflow`) encapsulating all raw pointer dereferences.

use core::marker::PhantomData;

use super::TreeStorage;
use super::raw::{
    BranchNode, BranchPtr, LeafNode, LeafPtr, NodePtr, branch_min, leaf_cap, leaf_min,
};

/// Opaque identity token for comparing node addresses in invariant checks without exposing
/// raw pointers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct NodeId(usize);

/// Maximum B+ tree height tracked inline on the stack (even at min fan-out 3, 3^48 > 2^76).
const MAX_PATH_DEPTH: usize = 48;

/// Stack-allocated record of child indices taken while descending from the root to a leaf.
///
/// Allows `insert` splits and `remove` rebalancing to locate each node in its parent
/// `BranchNode` in O(1) without scanning `parent.children`.
#[derive(Clone, Copy)]
pub(crate) struct ChildPath {
    indices: [u16; MAX_PATH_DEPTH],
    depth: u8,
}

impl ChildPath {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self {
            indices: [0; MAX_PATH_DEPTH],
            depth: 0,
        }
    }

    #[inline]
    pub(crate) fn push(&mut self, child_idx: usize) {
        let d = self.depth as usize;
        if d < MAX_PATH_DEPTH {
            self.indices[d] = child_idx as u16;
            self.depth = (d + 1) as u8;
        }
    }

    #[inline]
    pub(crate) fn pop(&mut self) -> Option<usize> {
        let d = self.depth as usize;
        if d == 0 {
            None
        } else {
            let next = d - 1;
            self.depth = next as u8;
            Some(self.indices[next] as usize)
        }
    }
}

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
    pub(crate) fn parent_id(self) -> Option<NodeId> {
        // SAFETY: `self.ptr` is valid for `'a`.
        unsafe { LeafNode::parent(self.ptr).map(|p| NodeId(p.addr())) }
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
    pub(crate) fn id(self) -> NodeId {
        NodeId(self.ptr.addr())
    }

    #[inline]
    pub(crate) fn len(self) -> usize {
        // SAFETY: `self.ptr` is valid for `'a`.
        unsafe { BranchNode::len(self.ptr) }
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

    #[inline]
    pub(crate) fn parent_id(self) -> Option<NodeId> {
        // SAFETY: `self.ptr` is valid for `'a`.
        unsafe { BranchNode::parent(self.ptr).map(|p| NodeId(p.addr())) }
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
    pub(crate) fn is_full(&self) -> bool {
        // SAFETY: Exclusive access via `self.storage`.
        unsafe { LeafNode::is_full(self.ptr) }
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

    /// Inserts `(key, value)` at `idx` into a non-full `LeafNode`, returning `(self, idx)`.
    #[inline]
    pub(crate) fn insert_no_split(self, idx: usize, key: K, value: V) -> (Self, usize) {
        debug_assert!(!self.is_full());
        // SAFETY: Leaf has room and is exclusively accessible via `self.storage`.
        unsafe {
            LeafNode::insert_at(self.ptr, idx, key, value);
        }
        self.storage.len += 1;
        (self, idx)
    }

    /// Splits a full `LeafNode` while inserting `(key, value)` at `idx`, returning a `SplitUp`
    /// state machine to propagate the promoted separator upward.
    ///
    /// When `path` is provided from tree descent, parent slot indices are popped in O(1).
    pub(crate) fn split_and_insert(
        self,
        idx: usize,
        key: K,
        value: V,
        mut path: Option<ChildPath>,
    ) -> SplitUp<'a, K, V>
    where
        K: Clone,
    {
        // SAFETY: Exclusive access to `self.ptr` and its parent.
        let parent = unsafe { LeafNode::parent(self.ptr) };
        let parent_idx = match parent {
            Some(p) => match path.as_mut().and_then(ChildPath::pop) {
                Some(i) => {
                    // SAFETY: `p` is the valid parent `BranchNode` of `self.ptr`.
                    debug_assert_eq!(i, unsafe {
                        BranchNode::index_of_child(p, self.ptr.to_erased())
                    });
                    i
                }
                // SAFETY: `p` is the valid parent `BranchNode` of `self.ptr`.
                None => unsafe { BranchNode::index_of_child(p, self.ptr.to_erased()) },
            },
            None => 0,
        };

        // Split the leaf (panic-safe: clones separator before mutating).
        // SAFETY: `self.ptr` is full and exclusively accessible.
        let (sep, right_leaf) = unsafe { LeafNode::split_and_insert(self.ptr, idx, key, value) };

        if self.storage.last_leaf == Some(self.ptr) {
            self.storage.last_leaf = Some(right_leaf);
        }
        self.storage.len += 1;

        let split_at = leaf_cap::<K, V>() / 2;
        let final_loc = if idx < split_at {
            (self.ptr, idx)
        } else {
            (right_leaf, idx - split_at)
        };

        SplitUp {
            storage: self.storage,
            parent,
            insert_idx: parent_idx,
            left_node: NodePtr::Leaf(self.ptr),
            sep,
            right_node: NodePtr::Leaf(right_leaf),
            final_loc,
            path,
        }
    }

    /// Removes the entry at `idx` and returns either the immediate successor slot (if no
    /// rebalancing is required) or an `UnderflowLeaf` handle to rebalance.
    ///
    /// When `path` is provided from tree descent, parent slot indices are popped in O(1).
    pub(crate) fn remove_at(
        self,
        idx: usize,
        mut path: Option<ChildPath>,
    ) -> ((K, V), LeafAfterRemove<'a, K, V>) {
        // SAFETY: Exclusive access via `self.storage`.
        let (kv, new_len, parent) = unsafe {
            let kv = LeafNode::remove_at(self.ptr, idx);
            (kv, LeafNode::len(self.ptr), LeafNode::parent(self.ptr))
        };
        self.storage.len -= 1;

        let after = match parent {
            None => {
                if new_len == 0 {
                    self.storage.root = None;
                    self.storage.first_leaf = None;
                    self.storage.last_leaf = None;
                    self.storage.height = 0;
                    // SAFETY: `self.ptr` is empty and no longer referenced anywhere.
                    unsafe {
                        LeafNode::dealloc(self.ptr);
                    }
                    LeafAfterRemove::Done(None)
                } else if idx < new_len {
                    LeafAfterRemove::Done(Some((self, idx)))
                } else {
                    LeafAfterRemove::Done(None)
                }
            }
            Some(parent_ptr) => {
                if new_len < leaf_min::<K, V>() {
                    let child_idx = match path.as_mut().and_then(ChildPath::pop) {
                        Some(i) => {
                            // SAFETY: `parent_ptr` is the valid parent `BranchNode` of `self.ptr`.
                            debug_assert_eq!(i, unsafe {
                                BranchNode::index_of_child(parent_ptr, self.ptr.to_erased())
                            });
                            i
                        }
                        // SAFETY: `parent_ptr` is the valid parent `BranchNode` of `self.ptr`.
                        None => unsafe {
                            BranchNode::index_of_child(parent_ptr, self.ptr.to_erased())
                        },
                    };
                    LeafAfterRemove::Underflow(UnderflowLeaf {
                        storage: self.storage,
                        leaf_ptr: self.ptr,
                        parent_ptr,
                        child_idx,
                        removed_idx: idx,
                        path,
                    })
                } else if idx < new_len {
                    LeafAfterRemove::Done(Some((self, idx)))
                } else {
                    // SAFETY: `self.ptr` is still valid in `self.storage`.
                    let next = unsafe { LeafNode::next(self.ptr) }
                        .map(|n| (LeafMut::from_raw(self.storage, n), 0));
                    LeafAfterRemove::Done(next)
                }
            }
        };

        (kv, after)
    }
}

/// Outcome of one upward step during `SplitUp::step`.
pub(crate) enum SplitStep<'a, K, V> {
    /// Propagation finished; returns the `(LeafMut, slot_idx)` of the inserted entry.
    Done((LeafMut<'a, K, V>, usize)),
    /// The parent `BranchNode` was full and split; continue propagating upward.
    Continue(SplitUp<'a, K, V>),
}

/// State machine for propagating a node split upward through `BranchNode` ancestors.
pub(crate) struct SplitUp<'a, K, V> {
    storage: &'a mut TreeStorage<K, V>,
    parent: Option<BranchPtr<K, V>>,
    insert_idx: usize,
    left_node: NodePtr<K, V>,
    sep: K,
    right_node: NodePtr<K, V>,
    final_loc: (LeafPtr<K, V>, usize),
    path: Option<ChildPath>,
}

impl<'a, K, V> SplitUp<'a, K, V> {
    /// Performs one upward split-propagation step: inserts into a non-full parent `BranchNode`,
    /// splits a full parent `BranchNode`, or grows a new root `BranchNode`.
    pub(crate) fn step(mut self) -> SplitStep<'a, K, V> {
        let Some(branch_ptr) = self.parent else {
            self.storage.height += 1;
            // SAFETY: `left_node` and `right_node` are valid roots of the two halves.
            let new_root = unsafe {
                BranchNode::new_root(
                    self.storage.height as u16,
                    self.left_node,
                    self.sep,
                    self.right_node,
                )
            };
            self.storage.root = Some(NodePtr::Branch(new_root));
            return SplitStep::Done((
                LeafMut::from_raw(self.storage, self.final_loc.0),
                self.final_loc.1,
            ));
        };

        // SAFETY: Exclusive access via `self.storage`.
        let is_full = unsafe { BranchNode::is_full(branch_ptr) };
        if !is_full {
            // SAFETY: `branch_ptr` is non-full and exclusively accessible.
            unsafe {
                BranchNode::insert_at(branch_ptr, self.insert_idx, self.sep, self.right_node);
            }
            return SplitStep::Done((
                LeafMut::from_raw(self.storage, self.final_loc.0),
                self.final_loc.1,
            ));
        }

        // Capture grandparent before splitting `branch_ptr`.
        // SAFETY: Exclusive access to `branch_ptr` and its grandparent.
        let grandparent = unsafe { BranchNode::parent(branch_ptr) };
        let gp_idx = match grandparent {
            Some(gp) => match self.path.as_mut().and_then(ChildPath::pop) {
                Some(i) => {
                    // SAFETY: `gp` is the valid parent `BranchNode` of `branch_ptr`.
                    debug_assert_eq!(i, unsafe {
                        BranchNode::index_of_child(gp, branch_ptr.to_erased())
                    });
                    i
                }
                // SAFETY: `gp` is the valid parent `BranchNode` of `branch_ptr`.
                None => unsafe { BranchNode::index_of_child(gp, branch_ptr.to_erased()) },
            },
            None => 0,
        };

        // SAFETY: `branch_ptr` is full and exclusively accessible.
        let (promoted, right_branch) = unsafe {
            BranchNode::split_and_insert(branch_ptr, self.insert_idx, self.sep, self.right_node)
        };

        SplitStep::Continue(SplitUp {
            storage: self.storage,
            parent: grandparent,
            insert_idx: gp_idx,
            left_node: NodePtr::Branch(branch_ptr),
            sep: promoted,
            right_node: NodePtr::Branch(right_branch),
            final_loc: self.final_loc,
            path: self.path,
        })
    }
}

/// Immediate outcome after removing an entry from a `LeafNode`.
pub(crate) enum LeafAfterRemove<'a, K, V> {
    /// No leaf underflow occurred; contains the immediate successor slot if any.
    Done(Option<(LeafMut<'a, K, V>, usize)>),
    /// Non-root `LeafNode` underflowed and must borrow or merge.
    Underflow(UnderflowLeaf<'a, K, V>),
}

/// Exclusive handle to an underflowing non-root `LeafNode` during removal rebalancing.
pub(crate) struct UnderflowLeaf<'a, K, V> {
    storage: &'a mut TreeStorage<K, V>,
    leaf_ptr: LeafPtr<K, V>,
    parent_ptr: BranchPtr<K, V>,
    child_idx: usize,
    removed_idx: usize,
    path: Option<ChildPath>,
}

impl<'a, K, V> UnderflowLeaf<'a, K, V> {
    #[inline]
    pub(crate) fn right_sibling_len(&self) -> Option<usize> {
        // SAFETY: Exclusive access to `self.parent_ptr` and its children.
        unsafe {
            if self.child_idx < BranchNode::len(self.parent_ptr) {
                match BranchNode::child_at(self.parent_ptr, self.child_idx + 1) {
                    NodePtr::Leaf(r) => Some(LeafNode::len(r)),
                    NodePtr::Branch(_) => unreachable!("leaf parent must have leaf children"),
                }
            } else {
                None
            }
        }
    }

    #[inline]
    pub(crate) fn left_sibling_len(&self) -> Option<usize> {
        // SAFETY: Exclusive access to `self.parent_ptr` and its children.
        unsafe {
            if self.child_idx > 0 {
                match BranchNode::child_at(self.parent_ptr, self.child_idx - 1) {
                    NodePtr::Leaf(l) => Some(LeafNode::len(l)),
                    NodePtr::Branch(_) => unreachable!("leaf parent must have leaf children"),
                }
            } else {
                None
            }
        }
    }

    /// Borrows the first entry from the right sibling leaf and updates the parent separator.
    pub(crate) fn borrow_from_right(self) -> Option<(LeafMut<'a, K, V>, usize)>
    where
        K: Clone,
    {
        // SAFETY: Exclusive access to `parent_ptr`, `leaf_ptr`, and distinct `right_leaf`.
        unsafe {
            let right_leaf = match BranchNode::child_at(self.parent_ptr, self.child_idx + 1) {
                NodePtr::Leaf(p) => p,
                NodePtr::Branch(_) => unreachable!("leaf parent must have leaf children"),
            };
            let new_sep = LeafNode::borrow_from_right(self.leaf_ptr, right_leaf);
            BranchNode::replace_key(self.parent_ptr, self.child_idx, new_sep);
        }
        Some((LeafMut::from_raw(self.storage, self.leaf_ptr), self.removed_idx))
    }

    /// Borrows the last entry from the left sibling leaf and updates the parent separator.
    pub(crate) fn borrow_from_left(self) -> Option<(LeafMut<'a, K, V>, usize)>
    where
        K: Clone,
    {
        // SAFETY: Exclusive access to `parent_ptr`, `leaf_ptr`, and distinct `left_leaf`.
        let l_len = unsafe {
            let left_leaf = match BranchNode::child_at(self.parent_ptr, self.child_idx - 1) {
                NodePtr::Leaf(p) => p,
                NodePtr::Branch(_) => unreachable!("leaf parent must have leaf children"),
            };
            let new_sep = LeafNode::borrow_from_left(left_leaf, self.leaf_ptr);
            BranchNode::replace_key(self.parent_ptr, self.child_idx - 1, new_sep);
            LeafNode::len(self.leaf_ptr)
        };
        if self.removed_idx + 1 < l_len {
            Some((
                LeafMut::from_raw(self.storage, self.leaf_ptr),
                self.removed_idx + 1,
            ))
        } else {
            // SAFETY: `self.leaf_ptr` is valid in `self.storage`.
            let next = unsafe { LeafNode::next(self.leaf_ptr) }?;
            Some((LeafMut::from_raw(self.storage, next), 0))
        }
    }

    /// Merges this leaf into its left sibling, deallocates this leaf, and returns a
    /// `BranchUnderflow` handle for its parent `BranchNode`.
    pub(crate) fn merge_with_left(self) -> BranchUnderflow<'a, K, V> {
        // SAFETY: Exclusive access to `parent_ptr`, `left_leaf`, and `leaf_ptr`.
        let saved_next = unsafe {
            let left_leaf = match BranchNode::child_at(self.parent_ptr, self.child_idx - 1) {
                NodePtr::Leaf(p) => p,
                NodePtr::Branch(_) => unreachable!("leaf parent must have leaf children"),
            };
            let old_left_len = LeafNode::len(left_leaf);
            LeafNode::merge_from_right(left_leaf, self.leaf_ptr);
            if self.storage.last_leaf == Some(self.leaf_ptr) {
                self.storage.last_leaf = Some(left_leaf);
            }
            let (_old_sep, _removed) =
                BranchNode::remove_key_and_right_child(self.parent_ptr, self.child_idx - 1);
            LeafNode::dealloc(self.leaf_ptr);

            let new_idx = old_left_len + self.removed_idx;
            let new_left_len = LeafNode::len(left_leaf);
            if new_idx < new_left_len {
                Some((left_leaf, new_idx))
            } else {
                LeafNode::next(left_leaf).map(|n| (n, 0))
            }
        };

        BranchUnderflow::new(self.storage, self.parent_ptr, saved_next, self.path)
    }

    /// Merges the right sibling into this leaf, deallocates the right sibling, and returns a
    /// `BranchUnderflow` handle for its parent `BranchNode`.
    pub(crate) fn merge_with_right(self) -> BranchUnderflow<'a, K, V> {
        // SAFETY: Exclusive access to `parent_ptr`, `leaf_ptr`, and `right_leaf`.
        unsafe {
            let right_leaf = match BranchNode::child_at(self.parent_ptr, 1) {
                NodePtr::Leaf(p) => p,
                NodePtr::Branch(_) => unreachable!("leaf parent must have leaf children"),
            };
            LeafNode::merge_from_right(self.leaf_ptr, right_leaf);
            if self.storage.last_leaf == Some(right_leaf) {
                self.storage.last_leaf = Some(self.leaf_ptr);
            }
            let (_old_sep, _removed) = BranchNode::remove_key_and_right_child(self.parent_ptr, 0);
            LeafNode::dealloc(right_leaf);
        }

        BranchUnderflow::new(
            self.storage,
            self.parent_ptr,
            Some((self.leaf_ptr, self.removed_idx)),
            self.path,
        )
    }
}

/// Exclusive handle to a `BranchNode` that may have underflowed after a child merge.
///
/// Caches `(parent_ptr, child_idx)` once upon construction (popped in O(1) from `ChildPath`
/// when available) so sibling checks, rotations, and merges never re-scan `parent.children`.
pub(crate) struct BranchUnderflow<'a, K, V> {
    storage: &'a mut TreeStorage<K, V>,
    branch_ptr: BranchPtr<K, V>,
    parent: Option<(BranchPtr<K, V>, usize)>,
    saved_next: Option<(LeafPtr<K, V>, usize)>,
    path: Option<ChildPath>,
}

impl<'a, K, V> BranchUnderflow<'a, K, V> {
    fn new(
        storage: &'a mut TreeStorage<K, V>,
        branch_ptr: BranchPtr<K, V>,
        saved_next: Option<(LeafPtr<K, V>, usize)>,
        mut path: Option<ChildPath>,
    ) -> Self {
        // SAFETY: `branch_ptr` and its parent are valid in `storage`.
        let parent = unsafe { BranchNode::parent(branch_ptr) }.map(|parent_ptr| {
            let child_idx = match path.as_mut().and_then(ChildPath::pop) {
                Some(i) => {
                    // SAFETY: `parent_ptr` is the valid parent of `branch_ptr`.
                    debug_assert_eq!(i, unsafe {
                        BranchNode::index_of_child(parent_ptr, branch_ptr.to_erased())
                    });
                    i
                }
                // SAFETY: `parent_ptr` is the valid parent of `branch_ptr`.
                None => unsafe { BranchNode::index_of_child(parent_ptr, branch_ptr.to_erased()) },
            };
            (parent_ptr, child_idx)
        });
        Self {
            storage,
            branch_ptr,
            parent,
            saved_next,
            path,
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        // SAFETY: Exclusive access via `self.storage`.
        unsafe { BranchNode::len(self.branch_ptr) }
    }

    #[inline]
    pub(crate) fn is_root(&self) -> bool {
        self.parent.is_none()
    }

    #[inline]
    pub(crate) fn needs_rebalance(&self) -> bool {
        !self.is_root() && self.len() < branch_min::<K>()
    }

    #[inline]
    pub(crate) fn right_sibling_len(&self) -> Option<usize> {
        let (parent_ptr, child_idx) = self.parent?;
        // SAFETY: Exclusive access via `self.storage`.
        unsafe {
            if child_idx < BranchNode::len(parent_ptr) {
                match BranchNode::child_at(parent_ptr, child_idx + 1) {
                    NodePtr::Branch(r) => Some(BranchNode::len(r)),
                    NodePtr::Leaf(_) => unreachable!("branch parent must have branch children"),
                }
            } else {
                None
            }
        }
    }

    #[inline]
    pub(crate) fn left_sibling_len(&self) -> Option<usize> {
        let (parent_ptr, child_idx) = self.parent?;
        // SAFETY: Exclusive access via `self.storage`.
        unsafe {
            if child_idx > 0 {
                match BranchNode::child_at(parent_ptr, child_idx - 1) {
                    NodePtr::Branch(l) => Some(BranchNode::len(l)),
                    NodePtr::Leaf(_) => unreachable!("branch parent must have branch children"),
                }
            } else {
                None
            }
        }
    }

    /// Finishes rebalancing with no further changes, returning the saved successor leaf slot.
    #[inline]
    pub(crate) fn finish(self) -> Option<(LeafMut<'a, K, V>, usize)> {
        self.saved_next
            .map(|(ptr, idx)| (LeafMut::from_raw(self.storage, ptr), idx))
    }

    /// Collapses an empty root `BranchNode` (0 keys, 1 child) and shrinks tree height by 1.
    pub(crate) fn collapse_root(self) -> Option<(LeafMut<'a, K, V>, usize)> {
        debug_assert!(self.is_root() && self.len() == 0);
        // SAFETY: Root branch has 1 remaining child at index 0.
        unsafe {
            let only_child = BranchNode::child_at(self.branch_ptr, 0);
            only_child.set_parent(None);
            self.storage.root = Some(only_child);
            self.storage.height -= 1;
            BranchNode::dealloc(self.branch_ptr);
        }
        self.finish()
    }

    /// Rotates one key/child from the right sibling `BranchNode` through the parent.
    pub(crate) fn rotate_from_right(self) -> Option<(LeafMut<'a, K, V>, usize)> {
        let (parent_ptr, child_idx) = self.parent.expect("non-root branch");
        // SAFETY: Exclusive access via `self.storage`.
        unsafe {
            BranchNode::rotate_from_right(parent_ptr, child_idx);
        }
        self.finish()
    }

    /// Rotates one key/child from the left sibling `BranchNode` through the parent.
    pub(crate) fn rotate_from_left(self) -> Option<(LeafMut<'a, K, V>, usize)> {
        let (parent_ptr, child_idx) = self.parent.expect("non-root branch");
        // SAFETY: Exclusive access via `self.storage`.
        unsafe {
            BranchNode::rotate_from_left(parent_ptr, child_idx - 1);
        }
        self.finish()
    }

    /// Merges this `BranchNode` with its left sibling (or right sibling if leftmost) and
    /// advances the `BranchUnderflow` handle to the parent `BranchNode`.
    pub(crate) fn merge_with_sibling(self) -> Self {
        let (parent_ptr, child_idx) = self.parent.expect("non-root branch");
        // SAFETY: Exclusive access via `self.storage`.
        unsafe {
            if child_idx > 0 {
                let left_branch = match BranchNode::child_at(parent_ptr, child_idx - 1) {
                    NodePtr::Branch(p) => p,
                    NodePtr::Leaf(_) => unreachable!("branch parent must have branch children"),
                };
                let (sep, _removed) =
                    BranchNode::remove_key_and_right_child(parent_ptr, child_idx - 1);
                BranchNode::merge_from_right(left_branch, self.branch_ptr, sep);
                BranchNode::dealloc(self.branch_ptr);
            } else {
                let right_branch = match BranchNode::child_at(parent_ptr, 1) {
                    NodePtr::Branch(p) => p,
                    NodePtr::Leaf(_) => unreachable!("branch parent must have branch children"),
                };
                let (sep, _removed) = BranchNode::remove_key_and_right_child(parent_ptr, 0);
                BranchNode::merge_from_right(self.branch_ptr, right_branch, sep);
                BranchNode::dealloc(right_branch);
            }
        }

        BranchUnderflow::new(self.storage, parent_ptr, self.saved_next, self.path)
    }
}
