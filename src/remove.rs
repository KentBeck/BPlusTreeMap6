//! Safe deletion (`remove`, `remove_entry`, `pop_first`, `pop_last`) and upward rebalancing
//! via sibling borrow, sibling merge, and root collapse.

use core::borrow::Borrow;

use crate::map::BPlusTreeMap;
use crate::node::{
    BranchUnderflow, ChildPath, LeafAfterRemove, LeafMut, UnderflowLeaf, branch_min, leaf_min,
};
use crate::search::search_leaf_with_path;

impl<K, V> BPlusTreeMap<K, V> {
    /// Removes a key from the map, returning the value at the key if the key
    /// was previously in the map.
    pub fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q> + Ord + Clone,
        Q: Ord + ?Sized,
    {
        self.remove_entry(key).map(|(_, v)| v)
    }

    /// Removes a key from the map, returning the stored key and value if the key
    /// was previously in the map.
    pub fn remove_entry<Q>(&mut self, key: &Q) -> Option<(K, V)>
    where
        K: Borrow<Q> + Ord + Clone,
        Q: Ord + ?Sized,
    {
        let (leaf, (res, path)) = self
            .storage
            .leaf_mut_with(|s| search_leaf_with_path(s, key))?;
        let idx = res.ok()?;
        Some(remove_from_leaf_with_path(leaf, idx, Some(path)).0)
    }

    /// Removes and returns the first element in the map.
    /// The key of this element is the minimum key that was in the map.
    pub fn pop_first(&mut self) -> Option<(K, V)>
    where
        K: Clone,
    {
        let leaf = self.storage.first_leaf_mut()?;
        Some(remove_from_leaf(leaf, 0).0)
    }

    /// Removes and returns the last element in the map.
    /// The key of this element is the maximum key that was in the map.
    pub fn pop_last(&mut self) -> Option<(K, V)>
    where
        K: Clone,
    {
        let leaf = self.storage.last_leaf_mut()?;
        let last_idx = leaf.len() - 1;
        Some(remove_from_leaf(leaf, last_idx).0)
    }
}

pub(crate) type LeafSlot<'a, K, V> = (LeafMut<'a, K, V>, usize);

/// Removes the entry at `(leaf, idx)`, rebalances upward if needed, and returns both the
/// removed `(K, V)` and the immediate successor `(LeafMut, slot_idx)` if one exists.
pub(crate) fn remove_from_leaf<'a, K: Clone, V>(
    leaf: LeafMut<'a, K, V>,
    idx: usize,
) -> ((K, V), Option<LeafSlot<'a, K, V>>) {
    remove_from_leaf_with_path(leaf, idx, None)
}

/// Same as `remove_from_leaf`, optionally using a descended `ChildPath` for O(1) parent lookups.
pub(crate) fn remove_from_leaf_with_path<'a, K: Clone, V>(
    leaf: LeafMut<'a, K, V>,
    idx: usize,
    path: Option<ChildPath>,
) -> ((K, V), Option<LeafSlot<'a, K, V>>) {
    let (kv, after) = leaf.remove_at(idx, path);
    let next_pos = match after {
        LeafAfterRemove::Done(next) => next,
        LeafAfterRemove::Underflow(underflow) => rebalance_leaf(underflow),
    };
    (kv, next_pos)
}

/// Rebalances an underflowing non-root `LeafNode` by borrowing from a sibling or merging.
fn rebalance_leaf<'a, K: Clone, V>(
    underflow: UnderflowLeaf<'a, K, V>,
) -> Option<(LeafMut<'a, K, V>, usize)> {
    // 1. Try borrowing from the right sibling leaf.
    if underflow
        .right_sibling_len()
        .is_some_and(|len| len > leaf_min::<K, V>())
    {
        return underflow.borrow_from_right();
    }

    // 2. Try borrowing from the left sibling leaf.
    if underflow
        .left_sibling_len()
        .is_some_and(|len| len > leaf_min::<K, V>())
    {
        return underflow.borrow_from_left();
    }

    // 3. Neither sibling can spare an entry; merge and rebalance the parent `BranchNode`.
    let parent_underflow = if underflow.left_sibling_len().is_some() {
        underflow.merge_with_left()
    } else {
        underflow.merge_with_right()
    };

    rebalance_branch(parent_underflow)
}

/// Rebalances an underflowing `BranchNode` upward, collapsing the root if it becomes empty.
fn rebalance_branch<'a, K, V>(
    mut branch: BranchUnderflow<'a, K, V>,
) -> Option<(LeafMut<'a, K, V>, usize)> {
    loop {
        if branch.is_root() {
            return if branch.len() == 0 {
                branch.collapse_root()
            } else {
                branch.finish()
            };
        }

        if !branch.needs_rebalance() {
            return branch.finish();
        }

        // 1. Try rotating from the right sibling `BranchNode`.
        if branch
            .right_sibling_len()
            .is_some_and(|len| len > branch_min::<K>())
        {
            return branch.rotate_from_right();
        }

        // 2. Try rotating from the left sibling `BranchNode`.
        if branch
            .left_sibling_len()
            .is_some_and(|len| len > branch_min::<K>())
        {
            return branch.rotate_from_left();
        }

        // 3. Merge with a sibling `BranchNode` and continue upward.
        branch = branch.merge_with_sibling();
    }
}
