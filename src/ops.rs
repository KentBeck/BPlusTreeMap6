//! Safe bulk and advanced operations: `retain`, `extract_if`, `split_off`, and `append`.

use alloc::vec::Vec;
use core::borrow::Borrow;
use core::cmp::Ordering;
use core::fmt;
use core::iter::FusedIterator;
use core::ops::{Bound, RangeBounds};

use crate::map::BPlusTreeMap;
use crate::node::LeafMut;
use crate::range::{resolve_range_endpoints, validate_range_bounds};
use crate::remove::remove_from_leaf;

/// An iterator produced by calling [`BPlusTreeMap::extract_if`].
pub struct ExtractIf<'a, K, V, F>
where
    K: Ord + Clone,
    F: FnMut(&K, &mut V) -> bool,
{
    curr: Option<(LeafMut<'a, K, V>, usize)>,
    pred: F,
    end_bound: Bound<K>,
}

impl<K: fmt::Debug + Ord + Clone, V: fmt::Debug, F: FnMut(&K, &mut V) -> bool> fmt::Debug
    for ExtractIf<'_, K, V, F>
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ExtractIf").finish_non_exhaustive()
    }
}

impl<K, V, F> ExtractIf<'_, K, V, F>
where
    K: Ord + Clone,
    F: FnMut(&K, &mut V) -> bool,
{
    #[inline]
    fn key_in_end_bound(&self, k: &K) -> bool {
        match &self.end_bound {
            Bound::Unbounded => true,
            Bound::Included(end) => k <= end,
            Bound::Excluded(end) => k < end,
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
            let (mut leaf, idx) = self.curr.take()?;

            let should_extract = {
                let (k, v) = leaf.kv_mut_at(idx);
                if !self.key_in_end_bound(k) {
                    return None;
                }
                (self.pred)(k, v)
            };

            if should_extract {
                let (kv, next_pos) = remove_from_leaf(leaf, idx);
                self.curr = next_pos;
                return Some(kv);
            } else {
                self.curr = leaf.advance_slot(idx);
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
    pub fn extract_if<F, R>(&mut self, range: R, pred: F) -> ExtractIf<'_, K, V, F>
    where
        K: Ord + Clone,
        R: RangeBounds<K>,
        F: FnMut(&K, &mut V) -> bool,
    {
        validate_range_bounds(&range);

        let end_bound = match range.end_bound() {
            Bound::Unbounded => Bound::Unbounded,
            Bound::Included(k) => Bound::Included(k.clone()),
            Bound::Excluded(k) => Bound::Excluded(k.clone()),
        };

        let curr = self
            .storage
            .leaf_mut_with(|s| resolve_range_endpoints(s, &range).map(|(fl, fi, _, _)| (fl, fi)));

        ExtractIf {
            curr,
            pred,
            end_bound,
        }
    }

    /// Retains only the elements specified by the predicate.
    ///
    /// In other words, remove all pairs `(k, v)` for which `f(&k, &mut v)` returns `false`.
    /// The elements are visited in ascending key order.
    pub fn retain<F>(&mut self, mut f: F)
    where
        K: Ord + Clone,
        F: FnMut(&K, &mut V) -> bool,
    {
        for _ in self.extract_if(.., |k, v| !f(k, v)) {}
    }

    /// Splits the collection into two at the given key. Returns everything after the given
    /// key, including the key.
    #[must_use]
    pub fn split_off<Q>(&mut self, key: &Q) -> Self
    where
        K: Borrow<Q> + Ord + Clone,
        Q: Ord + ?Sized,
    {
        if self.is_empty() {
            return Self::new();
        }

        // Fast paths when `key` is outside `[first, last]`.
        if self
            .first_key_value()
            .is_some_and(|(first_k, _)| first_k.borrow().cmp(key) != Ordering::Less)
        {
            return core::mem::take(self);
        }
        if self
            .last_key_value()
            .is_some_and(|(last_k, _)| last_k.borrow().cmp(key) == Ordering::Less)
        {
            return Self::new();
        }

        // Pop tail entries >= `key` in O(1) amortized per element via `last_leaf`, then build
        // the right map cleanly in sorted order.
        let mut moved = Vec::new();
        while let Some((last_k, _)) = self.last_key_value() {
            if last_k.borrow().cmp(key) == Ordering::Less {
                break;
            }
            if let Some(kv) = self.pop_last() {
                moved.push(kv);
            }
        }

        let mut right = Self::new();
        for (k, v) in moved.into_iter().rev() {
            right.insert(k, v);
        }
        right
    }

    /// Moves all elements from `other` into `self`, leaving `other` empty.
    ///
    /// If a key from `other` is already present in `self`, the respective value from `self`
    /// will be overwritten with the respective value from `other`.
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

        let other_owned = core::mem::take(other);
        for (k, v) in other_owned {
            self.insert(k, v);
        }
    }
}
