//! Core `BPlusTreeMap<K, V>` definition, lookups, and standard trait implementations.

use core::borrow::Borrow;
use core::cmp::Ordering;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::ops::Index;

use crate::node::{BulkBuilder, TreeStorage};
use crate::search::search_leaf_in;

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
        self.storage.len()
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
        let (leaf, res) = search_leaf_in(&self.storage, key)?;
        let idx = res.ok()?;
        Some(leaf.val_at(idx))
    }

    /// Returns the key-value pair corresponding to the supplied key.
    #[must_use]
    pub fn get_key_value<Q>(&self, k: &Q) -> Option<(&K, &V)>
    where
        K: Borrow<Q> + Ord,
        Q: Ord + ?Sized,
    {
        let (leaf, res) = search_leaf_in(&self.storage, k)?;
        let idx = res.ok()?;
        Some(leaf.kv_at(idx))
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
        let (leaf, res) = self.storage.leaf_mut_with(|s| search_leaf_in(s, key))?;
        let idx = res.ok()?;
        Some(leaf.into_val_mut(idx))
    }

    /// Returns the first key-value pair in the map. The key in this pair is the minimum key
    /// in the map.
    #[must_use]
    pub fn first_key_value(&self) -> Option<(&K, &V)> {
        let leaf = self.storage.first_leaf()?;
        Some(leaf.kv_at(0))
    }

    /// Returns the last key-value pair in the map. The key in this pair is the maximum key
    /// in the map.
    #[must_use]
    pub fn last_key_value(&self) -> Option<(&K, &V)> {
        let leaf = self.storage.last_leaf()?;
        Some(leaf.kv_at(leaf.len() - 1))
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
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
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
        for elt in self {
            elt.hash(state);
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
    fn from(arr: [(K, V); N]) -> Self {
        Self::from_iter(arr)
    }
}

impl<K: Ord + Clone, V> FromIterator<(K, V)> for BPlusTreeMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        let mut iter = iter.into_iter();
        let mut builder = BulkBuilder::new();

        while let Some((k, v)) = iter.next() {
            if let Err((k, v)) = builder.try_push_sorted(k, v) {
                // Input is not purely ascending; finish the sorted prefix in O(log N) and
                // insert the out-of-order key plus any remaining items normally.
                let mut map = Self {
                    storage: builder.finish(),
                };
                map.insert(k, v);
                for (rk, rv) in iter {
                    map.insert(rk, rv);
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
    fn extend<T: IntoIterator<Item = (K, V)>>(&mut self, iter: T) {
        for (k, v) in iter {
            self.insert(k, v);
        }
    }
}

impl<'a, K: Ord + Copy, V: Copy> Extend<(&'a K, &'a V)> for BPlusTreeMap<K, V> {
    #[inline]
    fn extend<T: IntoIterator<Item = (&'a K, &'a V)>>(&mut self, iter: T) {
        for (&k, &v) in iter {
            self.insert(k, v);
        }
    }
}
