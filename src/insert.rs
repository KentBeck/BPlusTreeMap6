//! Safe insertion delegating to recursive top-down `LeafNode`/`BranchNode` splitting.

use crate::map::BPlusTreeMap;
use crate::node::{LeafMut, insert_storage, insert_vacant_storage};

impl<K, V> BPlusTreeMap<K, V> {
    /// Inserts a key-value pair into the map.
    ///
    /// If the map did not have this key present, `None` is returned.
    /// If the map did have this key present, the value is updated, and the old
    /// value is returned. The key is not updated, matching [`std::collections::BTreeMap::insert`].
    #[inline]
    pub fn insert(&mut self, key: K, value: V) -> Option<V>
    where
        K: Ord + Clone,
    {
        insert_storage(&mut self.storage, key, value)
    }
}

/// Inserts a vacant `(key, value)` into `leaf` at `idx`: O(1) in-place when the leaf has room,
/// or recursive top-down split propagation when full. Returns the final `(LeafMut, slot_idx)`.
#[inline]
pub(crate) fn insert_into_leaf<'a, K: Ord + Clone, V>(
    leaf: LeafMut<'a, K, V>,
    idx: usize,
    key: K,
    value: V,
) -> (LeafMut<'a, K, V>, usize) {
    if !leaf.is_full() {
        leaf.insert_no_split(idx, key, value)
    } else {
        insert_vacant_storage(leaf.into_storage(), key, value)
    }
}
