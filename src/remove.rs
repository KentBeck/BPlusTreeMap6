//! Safe deletion (`remove`, `remove_entry`, `pop_first`, `pop_last`) delegating to recursive
//! top-down rebalancing via sibling borrow, sibling merge, and root collapse.

use core::borrow::Borrow;

use crate::map::BPlusTreeMap;
use crate::node::{pop_first_storage, pop_last_storage, remove_storage_by_cmp};

/// Counts structural rebalancing work performed by removals on a [`BPlusTreeMap`].
///
/// Available only with the `delete_profile` feature. Call
/// [`BPlusTreeMap::reset_delete_profile`] after building a tree to isolate the removal phase.
#[cfg(feature = "delete_profile")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DeleteProfile {
    pub leaf_rebalance_checks: usize,
    pub leaf_borrow_right: usize,
    pub leaf_borrow_left: usize,
    pub leaf_merges: usize,
    pub branch_rebalance_checks: usize,
    pub branch_rotate_right: usize,
    pub branch_rotate_left: usize,
    pub branch_merges: usize,
    pub root_collapses: usize,
}

impl<K, V> BPlusTreeMap<K, V> {
    /// Returns the accumulated deletion rebalancing counters for this map.
    #[cfg(feature = "delete_profile")]
    #[must_use]
    #[inline]
    pub fn delete_profile(&self) -> DeleteProfile {
        self.storage.delete_profile
    }

    /// Resets the deletion rebalancing counters for this map to zero.
    #[cfg(feature = "delete_profile")]
    #[inline]
    pub fn reset_delete_profile(&mut self) {
        self.storage.delete_profile = DeleteProfile::default();
    }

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
        remove_storage_by_cmp(&mut self.storage, |k| k.borrow().cmp(key))
    }

    /// Removes and returns the first element in the map.
    /// The key of this element is the minimum key that was in the map.
    pub fn pop_first(&mut self) -> Option<(K, V)>
    where
        K: Clone,
    {
        pop_first_storage(&mut self.storage)
    }

    /// Removes and returns the last element in the map.
    /// The key of this element is the maximum key that was in the map.
    pub fn pop_last(&mut self) -> Option<(K, V)>
    where
        K: Clone,
    {
        pop_last_storage(&mut self.storage)
    }
}
