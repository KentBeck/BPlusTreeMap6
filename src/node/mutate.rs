//! Recursive top-down tree mutations (`insert`, `remove`, `pop_first`, `pop_last`).
//!
//! Operates directly inside the `src/node/` unsafe boundary without reading `parent` pointers,
//! mirroring the recursive structure of `verification/BPlusTree/Insert.lean` and `Remove.lean`.

use core::cmp::Ordering;

use super::handles::{LeafMut, RemovedInPlace};
use super::raw::{
    BranchNode, BranchPtr, ErasedPtr, LeafNode, LeafPtr, NodePtr, branch_min, leaf_cap, leaf_min,
};
use super::TreeStorage;
use crate::search::{search_branch_child, search_leaf_keys};

/// Internal result of recursive `insert_node`.
enum InsertRes<K, V> {
    /// Key was already present; value replaced in place and old value returned.
    Replaced(V),
    /// Key was inserted without splitting this subtree; returns final `(leaf, slot_idx)`.
    Inserted(LeafPtr<K, V>, usize),
    /// This subtree split into `(self, sep, right)`; returns final `(leaf, slot_idx)`.
    Split {
        sep: K,
        right: NodePtr<K, V>,
        loc: (LeafPtr<K, V>, usize),
    },
}

impl<K, V> TreeStorage<K, V> {
    /// Inserts `(key, value)` recursively into this tree, returning `Some(old_val)` if `key`
    /// already existed or `None` if a new entry was inserted.
    ///
    /// Note on potential optimization: a flat non-recursive fast path for overwrites and non-full
    /// leaves speeds up cheap-compare/wide-leaf workloads (e.g. `u64` small maps and sequential
    /// inserts by ~10–25%), at the cost of a second root-to-leaf navigation on every split (which
    /// slows expensive-compare/narrow-leaf types like `String` by ~15%). Kept single-navigation
    /// recursive for simplicity.
    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V>
    where
        K: Ord + Clone,
    {
        let Some(root) = self.root else {
            self.insert_first_entry(key, value);
            return None;
        };

        let height = self.height;
        // SAFETY: `root` is a valid tree of height `height` uniquely owned by `self`.
        match unsafe { insert_node(self, root.to_erased(), height, key, value) } {
            InsertRes::Replaced(old) => Some(old),
            InsertRes::Inserted(_, _) => None,
            InsertRes::Split { sep, right, .. } => {
                grow_root(self, root, sep, right);
                None
            }
        }
    }

    /// Inserts a key known to be vacant (e.g. from `VacantEntry::insert_entry` when the target
    /// leaf is full) recursively into this tree, returning the final `(LeafMut, slot_idx)`.
    pub(crate) fn insert_vacant(&mut self, key: K, value: V) -> (LeafMut<'_, K, V>, usize)
    where
        K: Ord + Clone,
    {
        let Some(root) = self.root else {
            return self.insert_first_entry(key, value);
        };

        let height = self.height;
        // SAFETY: `root` is a valid tree of height `height` uniquely owned by `self`.
        let (leaf, idx) = match unsafe { insert_node(self, root.to_erased(), height, key, value) } {
            InsertRes::Replaced(_) => unreachable!("insert_vacant called with existing key"),
            InsertRes::Inserted(leaf, idx) => (leaf, idx),
            InsertRes::Split { sep, right, loc } => {
                grow_root(self, root, sep, right);
                loc
            }
        };
        (LeafMut::from_raw(self, leaf), idx)
    }

    /// Removes the entry matching `cmp` recursively from this tree, returning `(K, V)` if found.
    pub(crate) fn remove_by_cmp<F: Fn(&K) -> Ordering>(&mut self, cmp: F) -> Option<(K, V)>
    where
        K: Clone,
    {
        remove_with_guide(self, &ByCmp(cmp)).map(|r| r.kv)
    }

    /// Removes the entry matching `cmp` recursively from this tree, returning both `(K, V)` and
    /// the immediate post-rebalance successor slot if one exists.
    pub(crate) fn remove_with_next<F: Fn(&K) -> Ordering>(
        &mut self,
        cmp: F,
    ) -> Option<RemovedInPlace<'_, K, V>>
    where
        K: Clone,
    {
        let removed = remove_with_guide(self, &ByCmp(cmp))?;
        let next = removed
            .next
            .map(|(ptr, idx)| (LeafMut::from_raw(self, ptr), idx));
        Some((removed.kv, next))
    }

    /// Removes and returns the minimum `(K, V)` entry recursively from this tree.
    pub(crate) fn pop_first(&mut self) -> Option<(K, V)>
    where
        K: Clone,
    {
        remove_with_guide(self, &FirstEntry).map(|r| r.kv)
    }

    /// Removes and returns the maximum `(K, V)` entry recursively from this tree.
    pub(crate) fn pop_last(&mut self) -> Option<(K, V)>
    where
        K: Clone,
    {
        remove_with_guide(self, &LastEntry).map(|r| r.kv)
    }
}

#[cold]
fn grow_root<K, V>(
    storage: &mut TreeStorage<K, V>,
    left: NodePtr<K, V>,
    sep: K,
    right: NodePtr<K, V>,
) {
    storage.height += 1;
    // SAFETY: `left` and `right` are valid roots of the two halves at `height - 1`.
    let new_root = unsafe { BranchNode::new_root(storage.height as u16, left, sep, right) };
    storage.root = Some(NodePtr::Branch(new_root));
}

/// Recursively inserts `(key, value)` into the subtree rooted at `raw` (at `height`).
///
/// # Safety
/// `raw` must be a valid node at `height` (a `LeafNode` if `height == 0`, otherwise a
/// `BranchNode`) uniquely owned by `storage`.
unsafe fn insert_node<K: Ord + Clone, V>(
    storage: &mut TreeStorage<K, V>,
    raw: ErasedPtr,
    height: usize,
    key: K,
    value: V,
) -> InsertRes<K, V> {
    if height == 0 {
        let leaf = LeafPtr::<K, V>::from_erased(raw);
        // SAFETY: `leaf` is a valid `LeafNode` uniquely accessible via `storage`.
        unsafe {
            match search_leaf_keys(LeafNode::keys(leaf), &key) {
                Ok(idx) => InsertRes::Replaced(LeafNode::replace_val(leaf, idx, value)),
                Err(idx) => {
                    if !LeafNode::is_full(leaf) {
                        LeafNode::insert_at(leaf, idx, key, value);
                        storage.len += 1;
                        InsertRes::Inserted(leaf, idx)
                    } else {
                        split_leaf_and_insert(storage, leaf, idx, key, value)
                    }
                }
            }
        }
    } else {
        let branch = BranchPtr::<K, V>::from_erased(raw);
        // SAFETY: `branch` is a valid `BranchNode` at `height >= 1`.
        let (child_idx, child_raw) = unsafe {
            let idx = search_branch_child(BranchNode::keys(branch), &key);
            let child = *branch.children_ptr().add(idx);
            (idx, child)
        };

        // SAFETY: `child_raw` is a valid node at `height - 1` uniquely owned by `storage`.
        match unsafe { insert_node(storage, child_raw, height - 1, key, value) } {
            InsertRes::Split { sep, right, loc } => {
                // SAFETY: `branch` is still valid and exclusively accessible.
                unsafe { insert_split_into_branch(branch, child_idx, sep, right, loc) }
            }
            other => other,
        }
    }
}

#[cold]
unsafe fn split_leaf_and_insert<K: Clone, V>(
    storage: &mut TreeStorage<K, V>,
    leaf: LeafPtr<K, V>,
    idx: usize,
    key: K,
    value: V,
) -> InsertRes<K, V> {
    // SAFETY: Caller guarantees `leaf` is full and exclusively accessible.
    let (sep, right_leaf) = unsafe { LeafNode::split_and_insert(leaf, idx, key, value) };
    if storage.last_leaf == Some(leaf) {
        storage.last_leaf = Some(right_leaf);
    }
    storage.len += 1;

    let split_at = leaf_cap::<K, V>() / 2;
    let loc = if idx < split_at {
        (leaf, idx)
    } else {
        (right_leaf, idx - split_at)
    };
    InsertRes::Split {
        sep,
        right: NodePtr::Leaf(right_leaf),
        loc,
    }
}

#[cold]
unsafe fn insert_split_into_branch<K, V>(
    branch: BranchPtr<K, V>,
    child_idx: usize,
    sep: K,
    right: NodePtr<K, V>,
    loc: (LeafPtr<K, V>, usize),
) -> InsertRes<K, V> {
    // SAFETY: Caller guarantees `branch` and `right` are exclusively accessible.
    unsafe {
        if !BranchNode::is_full(branch) {
            BranchNode::insert_at(branch, child_idx, sep, right);
            InsertRes::Inserted(loc.0, loc.1)
        } else {
            let (promoted, right_branch) =
                BranchNode::split_and_insert(branch, child_idx, sep, right);
            InsertRes::Split {
                sep: promoted,
                right: NodePtr::Branch(right_branch),
                loc,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Recursive top-down deletion (`remove`, `pop_first`, `pop_last`)
// ---------------------------------------------------------------------------

/// Strategy selecting which child/slot to descend toward during recursive removal.
trait RemoveGuide<K> {
    fn branch_child(&self, keys: &[K]) -> usize;
    fn leaf_slot(&self, keys: &[K]) -> Option<usize>;
}

struct ByCmp<F>(F);

impl<K, F: Fn(&K) -> Ordering> RemoveGuide<K> for ByCmp<F> {
    #[inline]
    fn branch_child(&self, keys: &[K]) -> usize {
        keys.partition_point(|k| (self.0)(k) != Ordering::Greater)
    }

    #[inline]
    fn leaf_slot(&self, keys: &[K]) -> Option<usize> {
        let idx = keys.partition_point(|k| (self.0)(k) == Ordering::Less);
        if idx < keys.len() && (self.0)(&keys[idx]) == Ordering::Equal {
            Some(idx)
        } else {
            None
        }
    }
}

struct FirstEntry;

impl<K> RemoveGuide<K> for FirstEntry {
    #[inline]
    fn branch_child(&self, _keys: &[K]) -> usize {
        0
    }

    #[inline]
    fn leaf_slot(&self, keys: &[K]) -> Option<usize> {
        (!keys.is_empty()).then_some(0)
    }
}

struct LastEntry;

impl<K> RemoveGuide<K> for LastEntry {
    #[inline]
    fn branch_child(&self, keys: &[K]) -> usize {
        keys.len()
    }

    #[inline]
    fn leaf_slot(&self, keys: &[K]) -> Option<usize> {
        keys.len().checked_sub(1)
    }
}

/// Raw `(leaf, slot_idx)` location used internally during recursive mutations.
type RawLeafSlot<K, V> = (LeafPtr<K, V>, usize);

/// Removed entry paired with its post-rebalance successor leaf slot (if any).
struct Removed<K, V> {
    kv: (K, V),
    next: Option<RawLeafSlot<K, V>>,
}

/// Internal result of recursive `remove_node`.
struct RemoveOutcome<K, V> {
    kv: (K, V),
    next: Option<RawLeafSlot<K, V>>,
    underflow: bool,
    removed_idx: usize,
}

/// Shared recursive removal entry point for key lookup, `pop_first`, `pop_last`, and `ExtractIf`.
fn remove_with_guide<K: Clone, V, G: RemoveGuide<K>>(
    storage: &mut TreeStorage<K, V>,
    guide: &G,
) -> Option<Removed<K, V>> {
    let root = storage.root?;
    let height = storage.height;

    if height == 0 {
        let leaf = root.unwrap_leaf();
        // SAFETY: `leaf` is the valid root `LeafNode` uniquely owned by `storage`.
        unsafe {
            let idx = guide.leaf_slot(LeafNode::keys(leaf))?;
            let kv = LeafNode::remove_at(leaf, idx);
            storage.len -= 1;
            let new_len = LeafNode::len(leaf);
            let next = if new_len == 0 {
                storage.root = None;
                storage.first_leaf = None;
                storage.last_leaf = None;
                storage.height = 0;
                LeafNode::dealloc(leaf);
                None
            } else if idx < new_len {
                Some((leaf, idx))
            } else {
                None
            };
            return Some(Removed { kv, next });
        }
    }

    // SAFETY: `root` is a valid `BranchNode` at `height >= 1` uniquely owned by `storage`.
    let out = unsafe { remove_node(storage, root.to_erased(), height, guide) }?;
    if out.underflow {
        let root_branch = root.unwrap_branch();
        // SAFETY: `root_branch` is the valid root `BranchNode` uniquely owned by `storage`.
        unsafe {
            if BranchNode::len(root_branch) == 0 {
                #[cfg(feature = "delete_profile")]
                {
                    storage.delete_profile.root_collapses += 1;
                }
                let only_child = BranchNode::child_at(root_branch, 0);
                storage.root = Some(only_child);
                storage.height -= 1;
                BranchNode::dealloc(root_branch);
            }
        }
    }
    Some(Removed {
        kv: out.kv,
        next: out.next,
    })
}

/// Recursively removes the target entry from the non-root-leaf subtree rooted at `raw`.
///
/// # Safety
/// `raw` must be a valid node at `height` uniquely owned by `storage`, and `storage.height >= 1`
/// (so any `height == 0` node visited here is guaranteed to be a non-root `LeafNode`).
unsafe fn remove_node<K: Clone, V, G: RemoveGuide<K>>(
    storage: &mut TreeStorage<K, V>,
    raw: ErasedPtr,
    height: usize,
    guide: &G,
) -> Option<RemoveOutcome<K, V>> {
    if height == 0 {
        let leaf = LeafPtr::<K, V>::from_erased(raw);
        // SAFETY: `leaf` is a valid non-root `LeafNode` uniquely owned by `storage`.
        unsafe {
            let idx = guide.leaf_slot(LeafNode::keys(leaf))?;
            let kv = LeafNode::remove_at(leaf, idx);
            storage.len -= 1;
            let new_len = LeafNode::len(leaf);

            #[cfg(feature = "delete_profile")]
            {
                storage.delete_profile.leaf_rebalance_checks += 1;
            }

            if new_len < leaf_min::<K, V>() {
                Some(RemoveOutcome {
                    kv,
                    next: None,
                    underflow: true,
                    removed_idx: idx,
                })
            } else {
                let next = if idx < new_len {
                    Some((leaf, idx))
                } else {
                    LeafNode::next(leaf).map(|n| (n, 0))
                };
                Some(RemoveOutcome {
                    kv,
                    next,
                    underflow: false,
                    removed_idx: 0,
                })
            }
        }
    } else {
        let branch = BranchPtr::<K, V>::from_erased(raw);
        // SAFETY: `branch` is a valid `BranchNode` at `height >= 1`.
        let (child_idx, child_raw) = unsafe {
            let idx = guide.branch_child(BranchNode::keys(branch));
            let child = *branch.children_ptr().add(idx);
            (idx, child)
        };

        // SAFETY: `child_raw` is a valid node at `height - 1` uniquely owned by `storage`.
        let mut out = unsafe { remove_node(storage, child_raw, height - 1, guide) }?;
        if !out.underflow {
            return Some(out);
        }

        // SAFETY: `branch` and its children are exclusively accessible via `storage`.
        let merged = unsafe {
            if height == 1 {
                let (saved_next, merged) =
                    rebalance_child_leaf(storage, branch, child_idx, out.removed_idx);
                out.next = saved_next;
                merged
            } else {
                rebalance_child_branch(storage, branch, child_idx)
            }
        };

        if merged {
            #[cfg(feature = "delete_profile")]
            {
                storage.delete_profile.branch_rebalance_checks += 1;
            }
            // SAFETY: `branch` is still valid and exclusively accessible.
            out.underflow = unsafe { BranchNode::len(branch) < branch_min::<K>() };
        } else {
            out.underflow = false;
        }
        Some(out)
    }
}

/// Rebalances an underflowing `LeafNode` child at `child_idx` of `parent_ptr` by borrowing from
/// a sibling or merging. Returns `(successor_slot, did_merge)`.
#[cold]
unsafe fn rebalance_child_leaf<K: Clone, V>(
    storage: &mut TreeStorage<K, V>,
    parent_ptr: BranchPtr<K, V>,
    child_idx: usize,
    removed_idx: usize,
) -> (Option<RawLeafSlot<K, V>>, bool) {
    // SAFETY: Caller guarantees exclusive access to `parent_ptr` and all its leaf children.
    unsafe {
        let leaf_ptr = BranchNode::child_at(parent_ptr, child_idx).unwrap_leaf();
        let parent_len = BranchNode::len(parent_ptr);

        // 1. Try borrowing from the right sibling leaf.
        if child_idx < parent_len {
            let right_leaf = BranchNode::child_at(parent_ptr, child_idx + 1).unwrap_leaf();
            if LeafNode::len(right_leaf) > leaf_min::<K, V>() {
                #[cfg(feature = "delete_profile")]
                {
                    storage.delete_profile.leaf_borrow_right += 1;
                }
                let new_sep = LeafNode::borrow_from_right(leaf_ptr, right_leaf);
                BranchNode::replace_key(parent_ptr, child_idx, new_sep);
                return (Some((leaf_ptr, removed_idx)), false);
            }
        }

        // 2. Try borrowing from the left sibling leaf.
        if child_idx > 0 {
            let left_leaf = BranchNode::child_at(parent_ptr, child_idx - 1).unwrap_leaf();
            if LeafNode::len(left_leaf) > leaf_min::<K, V>() {
                #[cfg(feature = "delete_profile")]
                {
                    storage.delete_profile.leaf_borrow_left += 1;
                }
                let new_sep = LeafNode::borrow_from_left(left_leaf, leaf_ptr);
                BranchNode::replace_key(parent_ptr, child_idx - 1, new_sep);
                let l_len = LeafNode::len(leaf_ptr);
                let next = if removed_idx + 1 < l_len {
                    Some((leaf_ptr, removed_idx + 1))
                } else {
                    LeafNode::next(leaf_ptr).map(|n| (n, 0))
                };
                return (next, false);
            }
        }

        // 3. Merge with left sibling (or right sibling if leftmost).
        #[cfg(feature = "delete_profile")]
        {
            storage.delete_profile.leaf_merges += 1;
        }
        let saved_next = if child_idx > 0 {
            let left_leaf = BranchNode::child_at(parent_ptr, child_idx - 1).unwrap_leaf();
            let old_left_len = LeafNode::len(left_leaf);
            LeafNode::merge_from_right(left_leaf, leaf_ptr);
            if storage.last_leaf == Some(leaf_ptr) {
                storage.last_leaf = Some(left_leaf);
            }
            let (_old_sep, _removed) =
                BranchNode::remove_key_and_right_child(parent_ptr, child_idx - 1);
            LeafNode::dealloc(leaf_ptr);

            let new_idx = old_left_len + removed_idx;
            if new_idx < LeafNode::len(left_leaf) {
                Some((left_leaf, new_idx))
            } else {
                LeafNode::next(left_leaf).map(|n| (n, 0))
            }
        } else {
            let right_leaf = BranchNode::child_at(parent_ptr, 1).unwrap_leaf();
            LeafNode::merge_from_right(leaf_ptr, right_leaf);
            if storage.last_leaf == Some(right_leaf) {
                storage.last_leaf = Some(leaf_ptr);
            }
            let (_old_sep, _removed) = BranchNode::remove_key_and_right_child(parent_ptr, 0);
            LeafNode::dealloc(right_leaf);
            Some((leaf_ptr, removed_idx))
        };
        (saved_next, true)
    }
}

/// Rebalances an underflowing `BranchNode` child at `child_idx` of `parent_ptr` by rotating from
/// a sibling or merging. Returns `true` if a merge removed a key/child from `parent_ptr`.
#[cold]
unsafe fn rebalance_child_branch<K, V>(
    _storage: &mut TreeStorage<K, V>,
    parent_ptr: BranchPtr<K, V>,
    child_idx: usize,
) -> bool {
    // SAFETY: Caller guarantees exclusive access to `parent_ptr` and all its branch children.
    unsafe {
        let branch_ptr = BranchNode::child_at(parent_ptr, child_idx).unwrap_branch();
        let parent_len = BranchNode::len(parent_ptr);

        // 1. Try rotating from the right sibling branch.
        if child_idx < parent_len {
            let right_branch = BranchNode::child_at(parent_ptr, child_idx + 1).unwrap_branch();
            if BranchNode::len(right_branch) > branch_min::<K>() {
                #[cfg(feature = "delete_profile")]
                {
                    _storage.delete_profile.branch_rotate_right += 1;
                }
                BranchNode::rotate_from_right(parent_ptr, child_idx);
                return false;
            }
        }

        // 2. Try rotating from the left sibling branch.
        if child_idx > 0 {
            let left_branch = BranchNode::child_at(parent_ptr, child_idx - 1).unwrap_branch();
            if BranchNode::len(left_branch) > branch_min::<K>() {
                #[cfg(feature = "delete_profile")]
                {
                    _storage.delete_profile.branch_rotate_left += 1;
                }
                BranchNode::rotate_from_left(parent_ptr, child_idx - 1);
                return false;
            }
        }

        // 3. Merge with left sibling (or right sibling if leftmost).
        #[cfg(feature = "delete_profile")]
        {
            _storage.delete_profile.branch_merges += 1;
        }
        if child_idx > 0 {
            let left_branch = BranchNode::child_at(parent_ptr, child_idx - 1).unwrap_branch();
            let (sep, _removed) =
                BranchNode::remove_key_and_right_child(parent_ptr, child_idx - 1);
            BranchNode::merge_from_right(left_branch, branch_ptr, sep);
            BranchNode::dealloc(branch_ptr);
        } else {
            let right_branch = BranchNode::child_at(parent_ptr, 1).unwrap_branch();
            let (sep, _removed) = BranchNode::remove_key_and_right_child(parent_ptr, 0);
            BranchNode::merge_from_right(branch_ptr, right_branch, sep);
            BranchNode::dealloc(right_branch);
        }
        true
    }
}
