//! Safe bulk and advanced operations: `retain`, `extract_if`, `split_off`, and `append`.

use core::borrow::Borrow;
use core::cmp::Ordering;
use core::fmt;
use core::iter::FusedIterator;
use core::ops::{Bound, RangeBounds};

use crate::map::BPlusTreeMap;
use crate::node::{
    BulkBuilder, LeafMut, join_trees, remove_with_next_storage, split_off_storage,
};
use crate::range::{resolve_start_bound, validate_range_bounds};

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
                let (kv, next_pos) = match leaf.try_remove_no_underflow(idx) {
                    Ok(res) => res,
                    Err(leaf) => {
                        let target = leaf.key_at(idx).clone();
                        remove_with_next_storage(leaf.into_storage(), |k| k.cmp(&target))
                            .expect("extract_if target exists")
                    }
                };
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
            .leaf_mut_with(|s| resolve_start_bound(s, range.start_bound()));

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

    /// Splits the collection into two at the given key in $O(\log N)$ structural work.
    /// Returns everything after the given key, including the key.
    #[must_use]
    pub fn split_off<Q>(&mut self, key: &Q) -> Self
    where
        K: Borrow<Q> + Ord + Clone,
        Q: Ord + ?Sized,
    {
        let right_storage = split_off_storage(&mut self.storage, key);
        Self {
            storage: right_storage,
        }
    }

    /// Moves all elements from `other` into `self`, leaving `other` empty.
    ///
    /// If a key from `other` is already present in `self`, the respective value from `self`
    /// will be overwritten with the respective value from `other`.
    ///
    /// Uses $O(\log N)$ structural `join_trees` when key ranges are disjoint, direct insertion
    /// when `other` is tiny relative to `self`, and an $O(N + M)$ streaming sorted merge otherwise.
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
        let self_last_lt_other_first = self
            .last_key_value()
            .zip(other.first_key_value())
            .is_some_and(|((sl, _), (of, _))| sl < of);
        if self_last_lt_other_first {
            let left = core::mem::take(self).storage;
            let right = core::mem::take(other).storage;
            self.storage = join_trees(left, right);
            return;
        }

        let other_last_lt_self_first = other
            .last_key_value()
            .zip(self.first_key_value())
            .is_some_and(|((ol, _), (sf, _))| ol < sf);
        if other_last_lt_self_first {
            let left = core::mem::take(other).storage;
            let right = core::mem::take(self).storage;
            self.storage = join_trees(left, right);
            return;
        }

        // Fast path 2: tiny `other` into large `self` -> direct insertion avoids rebuilding `self`.
        if other.len() * 8 < self.len() {
            let other_owned = core::mem::take(other);
            for (k, v) in other_owned {
                self.insert(k, v);
            }
            return;
        }

        // General overlapping merge: linear O(N + M) sorted stream directly into BulkBuilder.
        let mut iter_a = core::mem::take(self).into_iter().peekable();
        let mut iter_b = core::mem::take(other).into_iter().peekable();
        let mut builder = BulkBuilder::new();

        loop {
            let ord = match (iter_a.peek(), iter_b.peek()) {
                (Some((ka, _)), Some((kb, _))) => ka.cmp(kb),
                (Some(_), None) => {
                    for (k, v) in iter_a {
                        let _ = builder.try_push_sorted(k, v);
                    }
                    break;
                }
                (None, Some(_)) => {
                    for (k, v) in iter_b {
                        let _ = builder.try_push_sorted(k, v);
                    }
                    break;
                }
                (None, None) => break,
            };

            match ord {
                Ordering::Less => {
                    let (k, v) = iter_a.next().unwrap();
                    let _ = builder.try_push_sorted(k, v);
                }
                Ordering::Greater => {
                    let (k, v) = iter_b.next().unwrap();
                    let _ = builder.try_push_sorted(k, v);
                }
                Ordering::Equal => {
                    // Match `std::collections::BTreeMap::append`: keep `self`'s key, `other`'s value.
                    let (k_self, _v_self) = iter_a.next().unwrap();
                    let (_k_other, v_other) = iter_b.next().unwrap();
                    let _ = builder.try_push_sorted(k_self, v_other);
                }
            }
        }

        self.storage = builder.finish();
    }
}
