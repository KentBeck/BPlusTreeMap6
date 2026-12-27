//! Safe Entry API (`Entry`, `OccupiedEntry`, `VacantEntry`) matching [`std::collections::btree_map`].

use core::fmt;

use crate::map::BPlusTreeMap;
use crate::node::{MutableLeaf, RemoveMode, TreeStorage};
use crate::search::search_leaf_in;

/// A view into a single entry in a map, which may either be vacant or occupied.
pub enum Entry<'a, K: 'a, V: 'a> {
    /// A vacant entry.
    Vacant(VacantEntry<'a, K, V>),
    /// An occupied entry.
    Occupied(OccupiedEntry<'a, K, V>),
}

enum VacantTarget<'a, K, V> {
    Empty(&'a mut TreeStorage<K, V>),
    Leaf(MutableLeaf<'a, K, V>, usize),
}

/// A view into a vacant entry in a [`BPlusTreeMap`].
pub struct VacantEntry<'a, K, V> {
    key: K,
    target: VacantTarget<'a, K, V>,
}

/// A view into an occupied entry in a [`BPlusTreeMap`].
pub struct OccupiedEntry<'a, K, V> {
    leaf: MutableLeaf<'a, K, V>,
    index: usize,
    mode: RemoveMode<K>,
}

impl<K: fmt::Debug + Ord, V: fmt::Debug> fmt::Debug for Entry<'_, K, V> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Entry::Vacant(vacant) => formatter.debug_tuple("Entry").field(vacant).finish(),
            Entry::Occupied(occupied) => formatter.debug_tuple("Entry").field(occupied).finish(),
        }
    }
}

impl<K: fmt::Debug + Ord, V> fmt::Debug for VacantEntry<'_, K, V> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("VacantEntry")
            .field(self.key())
            .finish()
    }
}

impl<K: fmt::Debug + Ord, V: fmt::Debug> fmt::Debug for OccupiedEntry<'_, K, V> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("OccupiedEntry")
            .field("key", self.key())
            .field("value", self.get())
            .finish()
    }
}

impl<'a, K, V> Entry<'a, K, V> {
    /// Ensures a value is in the entry by inserting the default if empty, and returns
    /// a mutable reference to the value in the entry.
    #[inline]
    pub fn or_insert(self, default: V) -> &'a mut V
    where
        K: Ord + Clone,
    {
        match self {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(default),
        }
    }

    /// Ensures a value is in the entry by inserting the result of the default function
    /// if empty, and returns a mutable reference to the value in the entry.
    #[inline]
    pub fn or_insert_with<F: FnOnce() -> V>(self, default: F) -> &'a mut V
    where
        K: Ord + Clone,
    {
        match self {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(default()),
        }
    }

    /// Ensures a value is in the entry by inserting, if empty, the result of the default
    /// function. This method allows for generating key-derived values for insertion by
    /// providing the default function a reference to the key that was moved during the
    /// `.entry(key)` method call.
    #[inline]
    pub fn or_insert_with_key<F: FnOnce(&K) -> V>(self, default: F) -> &'a mut V
    where
        K: Ord + Clone,
    {
        match self {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let value = default(entry.key());
                entry.insert(value)
            }
        }
    }

    /// Returns a reference to this entry's key.
    #[inline]
    #[must_use]
    pub fn key(&self) -> &K {
        match self {
            Entry::Occupied(entry) => entry.key(),
            Entry::Vacant(entry) => entry.key(),
        }
    }

    /// Provides in-place mutable access to an occupied entry before any potential inserts
    /// into the map.
    #[inline]
    #[must_use]
    pub fn and_modify<F>(mut self, modify: F) -> Self
    where
        F: FnOnce(&mut V),
    {
        if let Entry::Occupied(ref mut entry) = self {
            modify(entry.get_mut());
        }
        self
    }

    /// Sets the value of the entry, and returns an `OccupiedEntry`.
    #[inline]
    pub fn insert_entry(self, value: V) -> OccupiedEntry<'a, K, V>
    where
        K: Ord + Clone,
    {
        match self {
            Entry::Occupied(mut entry) => {
                entry.insert(value);
                entry
            }
            Entry::Vacant(entry) => entry.insert_entry(value),
        }
    }

    /// Ensures a value is in the entry by inserting the default value if empty, and returns
    /// a mutable reference to the value in the entry.
    #[inline]
    pub fn or_default(self) -> &'a mut V
    where
        K: Ord + Clone,
        V: Default,
    {
        match self {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => entry.insert(V::default()),
        }
    }
}

impl<'a, K, V> VacantEntry<'a, K, V> {
    /// Gets a reference to the key that would be used when inserting a value through the `VacantEntry`.
    #[inline]
    #[must_use]
    pub fn key(&self) -> &K {
        &self.key
    }

    /// Take ownership of the key.
    #[inline]
    #[must_use]
    pub fn into_key(self) -> K {
        self.key
    }

    /// Sets the value of the entry with the `VacantEntry`'s key, and returns a mutable
    /// reference to it.
    #[inline]
    pub fn insert(self, value: V) -> &'a mut V
    where
        K: Ord + Clone,
    {
        self.insert_entry(value).into_mut()
    }

    /// Sets the value of the entry with the `VacantEntry`'s key, and returns an `OccupiedEntry`.
    #[inline]
    pub fn insert_entry(self, value: V) -> OccupiedEntry<'a, K, V>
    where
        K: Ord + Clone,
    {
        let (leaf, index) = match self.target {
            VacantTarget::Empty(storage) => storage.insert_first_entry(self.key, value),
            VacantTarget::Leaf(leaf, index) => leaf.insert_vacant(index, self.key, value),
        };
        OccupiedEntry {
            leaf,
            index,
            mode: RemoveMode::ByComparator(K::cmp),
        }
    }
}

impl<'a, K, V> OccupiedEntry<'a, K, V> {
    /// Gets a reference to the key in the entry.
    #[inline]
    #[must_use]
    pub fn key(&self) -> &K {
        self.leaf.key_at(self.index)
    }

    /// Take the ownership of the key and value from the map.
    #[inline]
    pub fn remove_entry(self) -> (K, V)
    where
        K: Clone,
    {
        self.leaf.remove_entry(self.index, self.mode)
    }

    /// Gets a reference to the value in the entry.
    #[inline]
    #[must_use]
    pub fn get(&self) -> &V {
        self.leaf.value_at(self.index)
    }

    /// Gets a mutable reference to the value in the entry.
    #[inline]
    #[must_use]
    pub fn get_mut(&mut self) -> &mut V {
        self.leaf.mutable_value_at(self.index)
    }

    /// Converts the `OccupiedEntry` into a mutable reference to the value in the entry
    /// with a lifetime bound to the map itself.
    #[inline]
    #[must_use]
    pub fn into_mut(self) -> &'a mut V {
        self.leaf.into_mutable_value(self.index)
    }

    /// Sets the value of the entry, and returns the entry's old value.
    #[inline]
    pub fn insert(&mut self, value: V) -> V {
        self.leaf.replace_value(self.index, value)
    }

    /// Takes the value out of the entry, and returns it.
    #[inline]
    pub fn remove(self) -> V
    where
        K: Clone,
    {
        self.remove_entry().1
    }
}

impl<K, V> BPlusTreeMap<K, V> {
    /// Gets the given key's corresponding entry in the map for in-place manipulation.
    pub fn entry(&mut self, key: K) -> Entry<'_, K, V>
    where
        K: Ord,
    {
        if self.storage.is_empty() {
            return Entry::Vacant(VacantEntry {
                key,
                target: VacantTarget::Empty(&mut self.storage),
            });
        }
        let (leaf, position) = self
            .storage
            .mutable_leaf_with(|storage| search_leaf_in(storage, &key))
            .expect("non-empty tree must have a leaf");
        match position {
            Ok(index) => Entry::Occupied(OccupiedEntry {
                leaf,
                index,
                mode: RemoveMode::ByComparator(K::cmp),
            }),
            Err(index) => Entry::Vacant(VacantEntry {
                key,
                target: VacantTarget::Leaf(leaf, index),
            }),
        }
    }

    /// Returns the first entry in the map for in-place manipulation.
    /// The key of this entry is the minimum key in the map.
    #[must_use]
    pub fn first_entry(&mut self) -> Option<OccupiedEntry<'_, K, V>> {
        let leaf = self.storage.first_mutable_leaf()?;
        Some(OccupiedEntry {
            leaf,
            index: 0,
            mode: RemoveMode::First,
        })
    }

    /// Returns the last entry in the map for in-place manipulation.
    /// The key of this entry is the maximum key in the map.
    #[must_use]
    pub fn last_entry(&mut self) -> Option<OccupiedEntry<'_, K, V>> {
        let leaf = self.storage.last_mutable_leaf()?;
        let index = leaf.length() - 1;
        Some(OccupiedEntry {
            leaf,
            index,
            mode: RemoveMode::Last,
        })
    }
}
