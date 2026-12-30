//! Recursive top-down tree mutations (`insert`, `remove`, `pop_first`, `pop_last`).
//!
//! Operates directly inside the `src/node/` unsafe boundary without reading `parent` pointers,
//! mirroring the recursive structure of `verification/BPlusTree/Insert.lean` and `Remove.lean`.

use core::cmp::Ordering;

use super::TreeStorage;
use super::handles::{MutableLeaf, RemovedInPlace};
use super::raw::{
    BranchNode, BranchPointer, ErasedPointer, LeafNode, LeafPointer, NodePointer, branch_minimum,
    leaf_capacity, leaf_minimum,
};

/// Internal result of recursive `insert_node`.
enum InsertResult<K, V> {
    /// Key was already present; value replaced in place and old value returned.
    Replaced(V),
    /// Key was inserted without splitting this subtree; returns final `(leaf, slot_index)`.
    Inserted(LeafPointer<K, V>, usize),
    /// This subtree split into `(self, separator, right)`; returns final `(leaf, slot_index)`.
    Split {
        separator: K,
        right: NodePointer<K, V>,
        location: (LeafPointer<K, V>, usize),
    },
}

impl<K, V> TreeStorage<K, V> {
    /// Inserts `(key, value)` recursively into this tree, returning `Some(old_value)` if `key`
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
            InsertResult::Replaced(old) => Some(old),
            InsertResult::Inserted(_, _) => None,
            InsertResult::Split {
                separator, right, ..
            } => {
                grow_root(self, root, separator, right);
                None
            }
        }
    }

    /// Inserts a key known to be vacant (e.g. from `VacantEntry::insert_entry` when the target
    /// leaf is full) recursively into this tree, returning the final `(MutableLeaf, slot_index)`.
    pub(crate) fn insert_vacant(&mut self, key: K, value: V) -> (MutableLeaf<'_, K, V>, usize)
    where
        K: Ord + Clone,
    {
        let Some(root) = self.root else {
            return self.insert_first_entry(key, value);
        };

        let height = self.height;
        // SAFETY: `root` is a valid tree of height `height` uniquely owned by `self`.
        let (leaf, index) = match unsafe { insert_node(self, root.to_erased(), height, key, value) }
        {
            InsertResult::Replaced(_) => unreachable!("insert_vacant called with existing key"),
            InsertResult::Inserted(leaf, index) => (leaf, index),
            InsertResult::Split {
                separator,
                right,
                location,
            } => {
                grow_root(self, root, separator, right);
                location
            }
        };
        (MutableLeaf::from_raw(self, leaf), index)
    }

    /// Removes the entry matching `compare` recursively from this tree, returning `(K, V)` if found.
    pub(crate) fn remove_by_comparator<F: Fn(&K) -> Ordering>(&mut self, compare: F) -> Option<(K, V)>
    where
        K: Clone,
    {
        remove_with_guide(self, &ByComparator(compare)).map(|removed| removed.entry)
    }

    /// Removes the entry matching `compare` recursively from this tree, returning both `(K, V)` and
    /// the immediate post-rebalance successor slot if one exists.
    pub(crate) fn remove_with_next<F: Fn(&K) -> Ordering>(
        &mut self,
        compare: F,
    ) -> Option<RemovedInPlace<'_, K, V>>
    where
        K: Clone,
    {
        let removed = remove_with_guide(self, &ByComparator(compare))?;
        let next = removed
            .next
            .map(|(leaf, index)| (MutableLeaf::from_raw(self, leaf), index));
        Some((removed.entry, next))
    }

    /// Removes and returns the minimum `(K, V)` entry recursively from this tree.
    pub(crate) fn pop_first(&mut self) -> Option<(K, V)>
    where
        K: Clone,
    {
        remove_with_guide(self, &FirstEntry).map(|removed| removed.entry)
    }

    /// Removes and returns the maximum `(K, V)` entry recursively from this tree.
    pub(crate) fn pop_last(&mut self) -> Option<(K, V)>
    where
        K: Clone,
    {
        remove_with_guide(self, &LastEntry).map(|removed| removed.entry)
    }
}

#[cold]
fn grow_root<K, V>(
    storage: &mut TreeStorage<K, V>,
    left: NodePointer<K, V>,
    separator: K,
    right: NodePointer<K, V>,
) {
    storage.height += 1;
    // SAFETY: `left` and `right` are valid roots of the two halves at `height - 1`.
    let new_root = unsafe { BranchNode::new_root(storage.height as u16, left, separator, right) };
    storage.root = Some(NodePointer::Branch(new_root));
}

/// Recursively inserts `(key, value)` into the subtree rooted at `raw` (at `height`).
///
/// # Safety
/// `raw` must be a valid node at `height` (a `LeafNode` if `height == 0`, otherwise a
/// `BranchNode`) uniquely owned by `storage`.
unsafe fn insert_node<K: Ord + Clone, V>(
    storage: &mut TreeStorage<K, V>,
    raw: ErasedPointer,
    height: usize,
    key: K,
    value: V,
) -> InsertResult<K, V> {
    if height == 0 {
        let leaf = LeafPointer::<K, V>::from_erased(raw);
        // SAFETY: `leaf` is a valid `LeafNode` uniquely accessible via `storage`.
        unsafe {
            match LeafNode::search(leaf, &key) {
                Ok(index) => InsertResult::Replaced(LeafNode::replace_value(leaf, index, value)),
                Err(index) => {
                    if !LeafNode::is_full(leaf) {
                        LeafNode::insert_at(leaf, index, key, value);
                        storage.length += 1;
                        InsertResult::Inserted(leaf, index)
                    } else {
                        split_leaf_and_insert(storage, leaf, index, key, value)
                    }
                }
            }
        }
    } else {
        let branch = BranchPointer::<K, V>::from_erased(raw);
        // SAFETY: `branch` is a valid `BranchNode` at `height >= 1`.
        let (child_index, child_raw) = unsafe {
            let index = BranchNode::child_index_for(branch, &key);
            let child = *branch.children_pointer().add(index);
            (index, child)
        };

        // SAFETY: `child_raw` is a valid node at `height - 1` uniquely owned by `storage`.
        match unsafe { insert_node(storage, child_raw, height - 1, key, value) } {
            InsertResult::Split {
                separator,
                right,
                location,
            } => {
                // SAFETY: `branch` is still valid and exclusively accessible.
                unsafe { insert_split_into_branch(branch, child_index, separator, right, location) }
            }
            other => other,
        }
    }
}

#[cold]
unsafe fn split_leaf_and_insert<K: Clone, V>(
    storage: &mut TreeStorage<K, V>,
    leaf: LeafPointer<K, V>,
    index: usize,
    key: K,
    value: V,
) -> InsertResult<K, V> {
    // SAFETY: Caller guarantees `leaf` is full and exclusively accessible.
    let (separator, right_leaf) = unsafe { LeafNode::split_and_insert(leaf, index, key, value) };
    if storage.last_leaf == Some(leaf) {
        storage.last_leaf = Some(right_leaf);
    }
    storage.length += 1;

    let split_at = leaf_capacity::<K, V>() / 2;
    let location = if index < split_at {
        (leaf, index)
    } else {
        (right_leaf, index - split_at)
    };
    InsertResult::Split {
        separator,
        right: NodePointer::Leaf(right_leaf),
        location,
    }
}

#[cold]
unsafe fn insert_split_into_branch<K, V>(
    branch: BranchPointer<K, V>,
    child_index: usize,
    separator: K,
    right: NodePointer<K, V>,
    location: (LeafPointer<K, V>, usize),
) -> InsertResult<K, V> {
    // SAFETY: Caller guarantees `branch` and `right` are exclusively accessible.
    unsafe {
        if !BranchNode::is_full(branch) {
            BranchNode::insert_at(branch, child_index, separator, right);
            InsertResult::Inserted(location.0, location.1)
        } else {
            let (promoted, right_branch) =
                BranchNode::split_and_insert(branch, child_index, separator, right);
            InsertResult::Split {
                separator: promoted,
                right: NodePointer::Branch(right_branch),
                location,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Recursive top-down deletion (`remove`, `pop_first`, `pop_last`)
// ---------------------------------------------------------------------------

/// Strategy selecting which child/slot to descend toward during recursive removal.
trait RemoveGuide<K, V> {
    unsafe fn branch_child(&self, branch: BranchPointer<K, V>) -> usize;
    unsafe fn leaf_slot(&self, leaf: LeafPointer<K, V>) -> Option<usize>;
}

struct ByComparator<F>(F);

impl<K, V, F: Fn(&K) -> Ordering> RemoveGuide<K, V> for ByComparator<F> {
    #[inline]
    unsafe fn branch_child(&self, branch: BranchPointer<K, V>) -> usize {
        // SAFETY: Caller guarantees `branch` is valid for shared reads.
        unsafe { BranchNode::child_index_by(branch, &self.0) }
    }

    #[inline]
    unsafe fn leaf_slot(&self, leaf: LeafPointer<K, V>) -> Option<usize> {
        // SAFETY: Caller guarantees `leaf` is valid for shared reads.
        unsafe { LeafNode::search_by(leaf, &self.0).ok() }
    }
}

struct FirstEntry;

impl<K, V> RemoveGuide<K, V> for FirstEntry {
    #[inline]
    unsafe fn branch_child(&self, _branch: BranchPointer<K, V>) -> usize {
        0
    }

    #[inline]
    unsafe fn leaf_slot(&self, leaf: LeafPointer<K, V>) -> Option<usize> {
        // SAFETY: Caller guarantees `leaf` is valid for shared reads.
        unsafe { (LeafNode::length(leaf) > 0).then_some(0) }
    }
}

struct LastEntry;

impl<K, V> RemoveGuide<K, V> for LastEntry {
    #[inline]
    unsafe fn branch_child(&self, branch: BranchPointer<K, V>) -> usize {
        // SAFETY: Caller guarantees `branch` is valid for shared reads.
        unsafe { BranchNode::length(branch) }
    }

    #[inline]
    unsafe fn leaf_slot(&self, leaf: LeafPointer<K, V>) -> Option<usize> {
        // SAFETY: Caller guarantees `leaf` is valid for shared reads.
        unsafe { LeafNode::length(leaf).checked_sub(1) }
    }
}

/// Raw `(leaf, slot_index)` location used internally during recursive mutations.
type RawLeafSlot<K, V> = (LeafPointer<K, V>, usize);

/// Removed entry paired with its post-rebalance successor leaf slot (if any).
struct Removed<K, V> {
    entry: (K, V),
    next: Option<RawLeafSlot<K, V>>,
}

/// Internal result of recursive `remove_node`.
struct RemoveOutcome<K, V> {
    entry: (K, V),
    next: Option<RawLeafSlot<K, V>>,
    underflow: bool,
    removed_index: usize,
}

/// Shared recursive removal entry point for key lookup, `pop_first`, `pop_last`, and `ExtractIf`.
fn remove_with_guide<K: Clone, V, G: RemoveGuide<K, V>>(
    storage: &mut TreeStorage<K, V>,
    guide: &G,
) -> Option<Removed<K, V>> {
    let root = storage.root?;
    let height = storage.height;

    if height == 0 {
        let leaf = root.unwrap_leaf();
        // SAFETY: `leaf` is the valid root `LeafNode` uniquely owned by `storage`.
        unsafe {
            let index = guide.leaf_slot(leaf)?;
            let entry = LeafNode::remove_at(leaf, index);
            storage.length -= 1;
            let new_length = LeafNode::length(leaf);
            let next = if new_length == 0 {
                storage.root = None;
                storage.first_leaf = None;
                storage.last_leaf = None;
                storage.height = 0;
                LeafNode::deallocate(leaf);
                None
            } else if index < new_length {
                Some((leaf, index))
            } else {
                None
            };
            return Some(Removed { entry, next });
        }
    }

    // SAFETY: `root` is a valid `BranchNode` at `height >= 1` uniquely owned by `storage`.
    let outcome = unsafe { remove_node(storage, root.to_erased(), height, guide) }?;
    if outcome.underflow {
        let root_branch = root.unwrap_branch();
        // SAFETY: `root_branch` is the valid root `BranchNode` uniquely owned by `storage`.
        unsafe {
            if BranchNode::length(root_branch) == 0 {
                #[cfg(feature = "delete_profile")]
                {
                    storage.delete_profile.root_collapses += 1;
                }
                let only_child = BranchNode::child_at(root_branch, 0);
                storage.root = Some(only_child);
                storage.height -= 1;
                BranchNode::deallocate(root_branch);
            }
        }
    }
    Some(Removed {
        entry: outcome.entry,
        next: outcome.next,
    })
}

/// Recursively removes the target entry from the non-root-leaf subtree rooted at `raw`.
///
/// # Safety
/// `raw` must be a valid node at `height` uniquely owned by `storage`, and `storage.height >= 1`
/// (so any `height == 0` node visited here is guaranteed to be a non-root `LeafNode`).
unsafe fn remove_node<K: Clone, V, G: RemoveGuide<K, V>>(
    storage: &mut TreeStorage<K, V>,
    raw: ErasedPointer,
    height: usize,
    guide: &G,
) -> Option<RemoveOutcome<K, V>> {
    if height == 0 {
        let leaf = LeafPointer::<K, V>::from_erased(raw);
        // SAFETY: `leaf` is a valid non-root `LeafNode` uniquely owned by `storage`.
        unsafe {
            let index = guide.leaf_slot(leaf)?;
            let entry = LeafNode::remove_at(leaf, index);
            storage.length -= 1;
            let new_length = LeafNode::length(leaf);

            #[cfg(feature = "delete_profile")]
            {
                storage.delete_profile.leaf_rebalance_checks += 1;
            }

            if new_length < leaf_minimum::<K, V>() {
                Some(RemoveOutcome {
                    entry,
                    next: None,
                    underflow: true,
                    removed_index: index,
                })
            } else {
                let next = if index < new_length {
                    Some((leaf, index))
                } else {
                    LeafNode::next(leaf).map(|next_leaf| (next_leaf, 0))
                };
                Some(RemoveOutcome {
                    entry,
                    next,
                    underflow: false,
                    removed_index: 0,
                })
            }
        }
    } else {
        let branch = BranchPointer::<K, V>::from_erased(raw);
        // SAFETY: `branch` is a valid `BranchNode` at `height >= 1`.
        let (child_index, child_raw) = unsafe {
            let index = guide.branch_child(branch);
            let child = *branch.children_pointer().add(index);
            (index, child)
        };

        // SAFETY: `child_raw` is a valid node at `height - 1` uniquely owned by `storage`.
        let mut outcome = unsafe { remove_node(storage, child_raw, height - 1, guide) }?;
        if !outcome.underflow {
            return Some(outcome);
        }

        // SAFETY: `branch` and its children are exclusively accessible via `storage`.
        let merged = unsafe {
            if height == 1 {
                let (saved_next, merged) =
                    rebalance_child_leaf(storage, branch, child_index, outcome.removed_index);
                outcome.next = saved_next;
                merged
            } else {
                rebalance_child_branch(storage, branch, child_index)
            }
        };

        if merged {
            #[cfg(feature = "delete_profile")]
            {
                storage.delete_profile.branch_rebalance_checks += 1;
            }
            // SAFETY: `branch` is still valid and exclusively accessible.
            outcome.underflow = unsafe { BranchNode::length(branch) < branch_minimum::<K>() };
        } else {
            outcome.underflow = false;
        }
        Some(outcome)
    }
}

/// Rebalances an underflowing `LeafNode` child at `child_index` of `parent` by borrowing from
/// a sibling or merging. Returns `(successor_slot, did_merge)`.
#[cold]
unsafe fn rebalance_child_leaf<K: Clone, V>(
    storage: &mut TreeStorage<K, V>,
    parent: BranchPointer<K, V>,
    child_index: usize,
    removed_index: usize,
) -> (Option<RawLeafSlot<K, V>>, bool) {
    // SAFETY: Caller guarantees exclusive access to `parent` and all its leaf children.
    unsafe {
        let leaf = BranchNode::child_at(parent, child_index).unwrap_leaf();
        let parent_length = BranchNode::length(parent);

        // 1. Try borrowing from the right sibling leaf.
        if child_index < parent_length {
            let right_leaf = BranchNode::child_at(parent, child_index + 1).unwrap_leaf();
            if LeafNode::length(right_leaf) > leaf_minimum::<K, V>() {
                #[cfg(feature = "delete_profile")]
                {
                    storage.delete_profile.leaf_borrow_right += 1;
                }
                let new_separator = LeafNode::borrow_from_right(leaf, right_leaf);
                BranchNode::replace_key(parent, child_index, new_separator);
                return (Some((leaf, removed_index)), false);
            }
        }

        // 2. Try borrowing from the left sibling leaf.
        if child_index > 0 {
            let left_leaf = BranchNode::child_at(parent, child_index - 1).unwrap_leaf();
            if LeafNode::length(left_leaf) > leaf_minimum::<K, V>() {
                #[cfg(feature = "delete_profile")]
                {
                    storage.delete_profile.leaf_borrow_left += 1;
                }
                let new_separator = LeafNode::borrow_from_left(left_leaf, leaf);
                BranchNode::replace_key(parent, child_index - 1, new_separator);
                let leaf_length = LeafNode::length(leaf);
                let next = if removed_index + 1 < leaf_length {
                    Some((leaf, removed_index + 1))
                } else {
                    LeafNode::next(leaf).map(|next_leaf| (next_leaf, 0))
                };
                return (next, false);
            }
        }

        // 3. Merge with left sibling (or right sibling if leftmost).
        #[cfg(feature = "delete_profile")]
        {
            storage.delete_profile.leaf_merges += 1;
        }
        let saved_next = if child_index > 0 {
            let left_leaf = BranchNode::child_at(parent, child_index - 1).unwrap_leaf();
            let old_left_length = LeafNode::length(left_leaf);
            LeafNode::merge_from_right(left_leaf, leaf);
            if storage.last_leaf == Some(leaf) {
                storage.last_leaf = Some(left_leaf);
            }
            let (_old_separator, _removed) =
                BranchNode::remove_key_and_right_child(parent, child_index - 1);
            LeafNode::deallocate(leaf);

            let new_index = old_left_length + removed_index;
            if new_index < LeafNode::length(left_leaf) {
                Some((left_leaf, new_index))
            } else {
                LeafNode::next(left_leaf).map(|next_leaf| (next_leaf, 0))
            }
        } else {
            let right_leaf = BranchNode::child_at(parent, 1).unwrap_leaf();
            LeafNode::merge_from_right(leaf, right_leaf);
            if storage.last_leaf == Some(right_leaf) {
                storage.last_leaf = Some(leaf);
            }
            let (_old_separator, _removed) = BranchNode::remove_key_and_right_child(parent, 0);
            LeafNode::deallocate(right_leaf);
            Some((leaf, removed_index))
        };
        (saved_next, true)
    }
}

/// Rebalances an underflowing `BranchNode` child at `child_index` of `parent` by rotating from
/// a sibling or merging. Returns `true` if a merge removed a key/child from `parent`.
#[cold]
unsafe fn rebalance_child_branch<K, V>(
    _storage: &mut TreeStorage<K, V>,
    parent: BranchPointer<K, V>,
    child_index: usize,
) -> bool {
    // SAFETY: Caller guarantees exclusive access to `parent` and all its branch children.
    unsafe {
        let branch = BranchNode::child_at(parent, child_index).unwrap_branch();
        let parent_length = BranchNode::length(parent);

        // 1. Try rotating from the right sibling branch.
        if child_index < parent_length {
            let right_branch = BranchNode::child_at(parent, child_index + 1).unwrap_branch();
            if BranchNode::length(right_branch) > branch_minimum::<K>() {
                #[cfg(feature = "delete_profile")]
                {
                    _storage.delete_profile.branch_rotate_right += 1;
                }
                BranchNode::rotate_from_right(parent, child_index);
                return false;
            }
        }

        // 2. Try rotating from the left sibling branch.
        if child_index > 0 {
            let left_branch = BranchNode::child_at(parent, child_index - 1).unwrap_branch();
            if BranchNode::length(left_branch) > branch_minimum::<K>() {
                #[cfg(feature = "delete_profile")]
                {
                    _storage.delete_profile.branch_rotate_left += 1;
                }
                BranchNode::rotate_from_left(parent, child_index - 1);
                return false;
            }
        }

        // 3. Merge with left sibling (or right sibling if leftmost).
        #[cfg(feature = "delete_profile")]
        {
            _storage.delete_profile.branch_merges += 1;
        }
        if child_index > 0 {
            let left_branch = BranchNode::child_at(parent, child_index - 1).unwrap_branch();
            let (separator, _removed) =
                BranchNode::remove_key_and_right_child(parent, child_index - 1);
            BranchNode::merge_from_right(left_branch, branch, separator);
            BranchNode::deallocate(branch);
        } else {
            let right_branch = BranchNode::child_at(parent, 1).unwrap_branch();
            let (separator, _removed) = BranchNode::remove_key_and_right_child(parent, 0);
            BranchNode::merge_from_right(branch, right_branch, separator);
            BranchNode::deallocate(right_branch);
        }
        true
    }
}
