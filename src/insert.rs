//! Safe insertion and upward `LeafNode`/`BranchNode` splitting.

use crate::map::BPlusTreeMap;
use crate::node::{LeafMut, SplitStep, SplitUp};
use crate::search::search_leaf_in;

impl<K, V> BPlusTreeMap<K, V> {
    /// Inserts a key-value pair into the map.
    ///
    /// If the map did not have this key present, `None` is returned.
    /// If the map did have this key present, the value is updated, and the old
    /// value is returned. The key is not updated, matching [`std::collections::BTreeMap::insert`].
    pub fn insert(&mut self, key: K, value: V) -> Option<V>
    where
        K: Ord + Clone,
    {
        match self.storage.leaf_mut_with(|s| search_leaf_in(s, &key)) {
            None => {
                self.storage.insert_first_entry(key, value);
                None
            }
            Some((mut leaf, Ok(idx))) => Some(leaf.replace_val(idx, value)),
            Some((leaf, Err(idx))) => {
                insert_into_leaf(leaf, idx, key, value);
                None
            }
        }
    }
}

/// Inserts `(key, value)` into `leaf` at vacant index `idx`, splitting upward through
/// `BranchNode` ancestors as needed, and returns the final `(LeafMut, slot_idx)`.
pub(crate) fn insert_into_leaf<'a, K: Clone, V>(
    leaf: LeafMut<'a, K, V>,
    idx: usize,
    key: K,
    value: V,
) -> (LeafMut<'a, K, V>, usize) {
    if !leaf.is_full() {
        return leaf.insert_no_split(idx, key, value);
    }

    let mut split: SplitUp<'a, K, V> = leaf.split_and_insert(idx, key, value);
    loop {
        match split.step() {
            SplitStep::Done(loc) => return loc,
            SplitStep::Continue(next) => split = next,
        }
    }
}
