//! Safe insertion delegating to recursive top-down `LeafNode`/`BranchNode` splitting.

use crate::map::BPlusTreeMap;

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
        self.storage.insert(key, value)
    }
}
