//! Safe bulk and advanced operations: `retain`, `extract_if`, `split_off`, and `append`.

use core::borrow::Borrow;
use core::cmp::Ordering;
use core::fmt;
use core::iter::FusedIterator;
use core::ops::{Bound, RangeBounds};

use crate::map::BPlusTreeMap;
use crate::node::{BulkBuilder, MutableLeaf};
use crate::range::{resolve_start_bound, validate_range_bounds};

/// An iterator produced by calling [`BPlusTreeMap::extract_if`].
pub struct ExtractIf<'a, K, V, F>
where
    K: Ord + Clone,
    F: FnMut(&K, &mut V) -> bool,
{
    current: Option<(MutableLeaf<'a, K, V>, usize)>,
    predicate: F,
    end_bound: Bound<K>,
}

impl<K: fmt::Debug + Ord + Clone, V: fmt::Debug, F: FnMut(&K, &mut V) -> bool> fmt::Debug
    for ExtractIf<'_, K, V, F>
{
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_struct("ExtractIf").finish_non_exhaustive()
    }
}

impl<K, V, F> ExtractIf<'_, K, V, F>
where
    K: Ord + Clone,
    F: FnMut(&K, &mut V) -> bool,
{
    #[inline]
    fn key_in_end_bound(&self, key: &K) -> bool {
        match &self.end_bound {
            Bound::Unbounded => true,
            Bound::Included(end) => key <= end,
            Bound::Excluded(end) => key < end,
        }
    }
}

impl<K, V, F> Iterator for ExtractIf<'_, K, V, F>
where
    K: Ord + Clone,
    F: FnMut(&K, &mut V) -> bool,
{
    type Item = (K, V);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let (mut leaf, index) = self.current.take()?;

            let should_extract = {
                let (key, value) = leaf.mutable_entry_at(index);
                if !self.key_in_end_bound(key) {
                    return None;
                }
                (self.predicate)(key, value)
            };

            if should_extract {
                let (entry, next_position) = leaf.remove_with_next(index);
                self.current = next_position;
                return Some(entry);
            } else {
                self.current = leaf.advance_slot(index);
            }
        }
    }
}

impl<K, V, F> FusedIterator for ExtractIf<'_, K, V, F>
where
    K: Ord + Clone,
    F: FnMut(&K, &mut V) -> bool,
{
}

impl<K, V> BPlusTreeMap<K, V> {
    /// Creates an iterator that visits elements (key-value pairs) in the specified range
    /// in ascending key order and uses a closure to determine if an element should be removed.
    ///
    /// If the closure returns `true`, the element is removed from the map and yielded.
    /// If the closure returns `false`, or panics, the element remains in the map and will not
    /// be yielded.
    pub fn extract_if<F, R>(&mut self, range: R, predicate: F) -> ExtractIf<'_, K, V, F>
    where
        K: Ord + Clone,
        R: RangeBounds<K>,
        F: FnMut(&K, &mut V) -> bool,
    {
        validate_range_bounds(&range);

        let end_bound = match range.end_bound() {
            Bound::Unbounded => Bound::Unbounded,
            Bound::Included(key) => Bound::Included(key.clone()),
            Bound::Excluded(key) => Bound::Excluded(key.clone()),
        };

        let current = self
            .storage
            .mutable_leaf_with(|storage| resolve_start_bound(storage, range.start_bound()));

        ExtractIf {
            current,
            predicate,
            end_bound,
        }
    }

    /// Retains only the elements specified by the predicate.
    ///
    /// In other words, remove all pairs `(key, value)` for which `predicate(&key, &mut value)`
    /// returns `false`. The elements are visited in ascending key order.
    pub fn retain<F>(&mut self, mut predicate: F)
    where
        K: Ord + Clone,
        F: FnMut(&K, &mut V) -> bool,
    {
        for _ in self.extract_if(.., |key, value| !predicate(key, value)) {}
    }

    /// Splits the collection into two at the given key in $O(\log N)$ structural work.
    /// Returns everything after the given key, including the key.
    #[must_use]
    pub fn split_off<Q>(&mut self, key: &Q) -> Self
    where
        K: Borrow<Q> + Ord + Clone,
        Q: Ord + ?Sized,
    {
        Self {
            storage: self.storage.split_off(key),
        }
    }

    /// Moves all elements from `other` into `self`, leaving `other` empty.
    ///
    /// If a key from `other` is already present in `self`, the respective value from `self`
    /// will be overwritten with the respective value from `other`.
    ///
    /// Uses $O(\log N)$ structural `TreeStorage::join` when key ranges are disjoint, direct
    /// insertion when `other` is tiny relative to `self`, and an $O(N + M)$ streaming sorted
    /// merge otherwise.
    pub fn append(&mut self, other: &mut Self)
    where
        K: Ord + Clone,
    {
        if other.is_empty() {
            return;
        }
        if self.is_empty() {
            core::mem::swap(self, other);
            return;
        }

        // Fast path 1: completely disjoint key ranges -> O(log N) structural tree join!
        let self_last_before_other_first = self
            .last_key_value()
            .zip(other.first_key_value())
            .is_some_and(|((self_last, _), (other_first, _))| self_last < other_first);
        if self_last_before_other_first {
            let left = core::mem::take(self).storage;
            let right = core::mem::take(other).storage;
            self.storage = left.join(right);
            return;
        }

        let other_last_before_self_first = other
            .last_key_value()
            .zip(self.first_key_value())
            .is_some_and(|((other_last, _), (self_first, _))| other_last < self_first);
        if other_last_before_self_first {
            let left = core::mem::take(other).storage;
            let right = core::mem::take(self).storage;
            self.storage = left.join(right);
            return;
        }

        // Fast path 2: tiny `other` into large `self` -> direct insertion avoids rebuilding `self`.
        if other.len() * 8 < self.len() {
            let other_owned = core::mem::take(other);
            for (key, value) in other_owned {
                self.insert(key, value);
            }
            return;
        }

        // General overlapping merge: linear O(N + M) sorted stream directly into BulkBuilder.
        let mut left_iterator = core::mem::take(self).into_iter().peekable();
        let mut right_iterator = core::mem::take(other).into_iter().peekable();
        let mut builder = BulkBuilder::new();

        loop {
            let ordering = match (left_iterator.peek(), right_iterator.peek()) {
                (Some((left_key, _)), Some((right_key, _))) => left_key.cmp(right_key),
                (Some(_), None) => {
                    for (key, value) in left_iterator {
                        builder.push_ascending(key, value);
                    }
                    break;
                }
                (None, Some(_)) => {
                    for (key, value) in right_iterator {
                        builder.push_ascending(key, value);
                    }
                    break;
                }
                (None, None) => break,
            };

            match ordering {
                Ordering::Less => {
                    let (key, value) = left_iterator.next().unwrap();
                    builder.push_ascending(key, value);
                }
                Ordering::Greater => {
                    let (key, value) = right_iterator.next().unwrap();
                    builder.push_ascending(key, value);
                }
                Ordering::Equal => {
                    // Match `std::collections::BTreeMap::append`: keep `self`'s key, `other`'s value.
                    let (self_key, _self_value) = left_iterator.next().unwrap();
                    let (_other_key, other_value) = right_iterator.next().unwrap();
                    builder.push_ascending(self_key, other_value);
                }
            }
        }

        self.storage = builder.finish();
    }
}
