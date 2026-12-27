//! Core `BPlusTreeMap<K, V>` definition, lookups, insertions, removals, and standard traits.

use core::borrow::Borrow;
use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::ops::Index;

use crate::node::{BulkBuilder, TreeStorage};
use crate::search::search_leaf_in;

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

/// An ordered map implemented as a B+ tree, designed as a plug-compatible replacement
/// for [`std::collections::BTreeMap`].
///
/// All key-value pairs live in doubly-linked `LeafNode`s; `BranchNode`s store inline
/// separator keys for high fan-out and cache-friendly search.
pub struct BPlusTreeMap<K, V> {
    pub(crate) storage: TreeStorage<K, V>,
}

impl<K, V> BPlusTreeMap<K, V> {
    /// Makes a new, empty `BPlusTreeMap`.
    ///
    /// Does not allocate anything on its own.
    #[must_use]
    #[inline]
    pub const fn new() -> Self {
        Self {
            storage: TreeStorage::new(),
        }
    }

    /// Returns the number of elements in the map.
    #[must_use]
    #[inline]
    pub fn len(&self) -> usize {
        self.storage.length()
    }

    /// Returns `true` if the map contains no elements.
    #[must_use]
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.storage.is_empty()
    }

    /// Clears the map, removing all elements and freeing all nodes.
    #[inline]
    pub fn clear(&mut self) {
        self.storage.clear();
    }

    /// Returns a reference to the value corresponding to the key.
    #[must_use]
    pub fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q> + Ord,
        Q: Ord + ?Sized,
    {
        let (leaf, position) = search_leaf_in(&self.storage, key)?;
        let index = position.ok()?;
        Some(leaf.value_at(index))
    }

    /// Returns the key-value pair corresponding to the supplied key.
    #[must_use]
    pub fn get_key_value<Q>(&self, key: &Q) -> Option<(&K, &V)>
    where
        K: Borrow<Q> + Ord,
        Q: Ord + ?Sized,
    {
        let (leaf, position) = search_leaf_in(&self.storage, key)?;
        let index = position.ok()?;
        Some(leaf.entry_at(index))
    }

    /// Returns `true` if the map contains a value for the specified key.
    #[must_use]
    pub fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q> + Ord,
        Q: Ord + ?Sized,
    {
        self.get(key).is_some()
    }

    /// Returns a mutable reference to the value corresponding to the key.
    #[must_use]
    pub fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q> + Ord,
        Q: Ord + ?Sized,
    {
        let (leaf, position) = self
            .storage
            .mutable_leaf_with(|storage| search_leaf_in(storage, key))?;
        let index = position.ok()?;
        Some(leaf.into_mutable_value(index))
    }

    /// Returns the first key-value pair in the map. The key in this pair is the minimum key
    /// in the map.
    #[must_use]
    pub fn first_key_value(&self) -> Option<(&K, &V)> {
        let leaf = self.storage.first_leaf()?;
        Some(leaf.entry_at(0))
    }

    /// Returns the last key-value pair in the map. The key in this pair is the maximum key
    /// in the map.
    #[must_use]
    pub fn last_key_value(&self) -> Option<(&K, &V)> {
        let leaf = self.storage.last_leaf()?;
        Some(leaf.entry_at(leaf.length() - 1))
    }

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

    /// Removes a key from the map, returning the value at the key if the key
    /// was previously in the map.
    pub fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q> + Ord + Clone,
        Q: Ord + ?Sized,
    {
        self.remove_entry(key).map(|(_, value)| value)
    }

    /// Removes a key from the map, returning the stored key and value if the key
    /// was previously in the map.
    pub fn remove_entry<Q>(&mut self, key: &Q) -> Option<(K, V)>
    where
        K: Borrow<Q> + Ord + Clone,
        Q: Ord + ?Sized,
    {
        self.storage
            .remove_by_comparator(|candidate| candidate.borrow().cmp(key))
    }

    /// Removes and returns the first element in the map.
    /// The key of this element is the minimum key that was in the map.
    pub fn pop_first(&mut self) -> Option<(K, V)>
    where
        K: Clone,
    {
        self.storage.pop_first()
    }

    /// Removes and returns the last element in the map.
    /// The key of this element is the maximum key that was in the map.
    pub fn pop_last(&mut self) -> Option<(K, V)>
    where
        K: Clone,
    {
        self.storage.pop_last()
    }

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
}

impl<K, V> Default for BPlusTreeMap<K, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Clone, V: Clone> Clone for BPlusTreeMap<K, V> {
    #[inline]
    fn clone(&self) -> Self {
        Self {
            storage: self.storage.clone(),
        }
    }

    #[inline]
    fn clone_from(&mut self, source: &Self) {
        self.storage.clone_from(&source.storage);
    }
}

impl<K: fmt::Debug, V: fmt::Debug> fmt::Debug for BPlusTreeMap<K, V> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_map().entries(self.iter()).finish()
    }
}

impl<K: PartialEq, V: PartialEq> PartialEq for BPlusTreeMap<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}

impl<K: Eq, V: Eq> Eq for BPlusTreeMap<K, V> {}

impl<K: PartialOrd, V: PartialOrd> PartialOrd for BPlusTreeMap<K, V> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        self.iter().partial_cmp(other.iter())
    }
}

impl<K: Ord, V: Ord> Ord for BPlusTreeMap<K, V> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.iter().cmp(other.iter())
    }
}

impl<K: Hash, V: Hash> Hash for BPlusTreeMap<K, V> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.len().hash(state);
        for element in self {
            element.hash(state);
        }
    }
}

impl<K, Q, V> Index<&Q> for BPlusTreeMap<K, V>
where
    K: Borrow<Q> + Ord,
    Q: Ord + ?Sized,
{
    type Output = V;

    /// Returns a reference to the value corresponding to the supplied key.
    ///
    /// # Panics
    ///
    /// Panics if the key is not present in the `BPlusTreeMap`.
    #[inline]
    fn index(&self, key: &Q) -> &V {
        self.get(key).expect("no entry found for key")
    }
}

impl<K: Ord + Clone, V, const N: usize> From<[(K, V); N]> for BPlusTreeMap<K, V> {
    fn from(array: [(K, V); N]) -> Self {
        Self::from_iter(array)
    }
}

impl<K: Ord + Clone, V> FromIterator<(K, V)> for BPlusTreeMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iterable: T) -> Self {
        let mut iterator = iterable.into_iter();
        let mut builder = BulkBuilder::new();

        while let Some((key, value)) = iterator.next() {
            if let Err((key, value)) = builder.try_push_sorted(key, value) {
                // Input is not purely ascending; finish the sorted prefix in O(log N) and
                // insert the out-of-order key plus any remaining items normally.
                let mut map = Self {
                    storage: builder.finish(),
                };
                map.insert(key, value);
                for (remaining_key, remaining_value) in iterator {
                    map.insert(remaining_key, remaining_value);
                }
                return map;
            }
        }

        Self {
            storage: builder.finish(),
        }
    }
}

impl<K: Ord + Clone, V> Extend<(K, V)> for BPlusTreeMap<K, V> {
    #[inline]
    fn extend<T: IntoIterator<Item = (K, V)>>(&mut self, iterable: T) {
        for (key, value) in iterable {
            self.insert(key, value);
        }
    }
}

impl<'a, K: Ord + Copy, V: Copy> Extend<(&'a K, &'a V)> for BPlusTreeMap<K, V> {
    #[inline]
    fn extend<T: IntoIterator<Item = (&'a K, &'a V)>>(&mut self, iterable: T) {
        for (&key, &value) in iterable {
            self.insert(key, value);
        }
    }
}
