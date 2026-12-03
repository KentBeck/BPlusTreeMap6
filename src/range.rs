//! Safe bounded range iterators (`Range`, `RangeMut`) over doubly-linked `LeafNode`s.

use core::borrow::Borrow;
use core::cmp::Ordering;
use core::fmt;
use core::iter::FusedIterator;
use core::ops::{Bound, RangeBounds};

use crate::map::BPlusTreeMap;
use crate::node::{LeafCursor, LeafCursorMut, LeafRef, TreeStorage};
use crate::search::search_leaf_in;

/// Validates range bounds with the exact panic semantics of [`std::collections::BTreeMap::range`].
pub(crate) fn validate_range_bounds<T, R>(range: &R)
where
    T: Ord + ?Sized,
    R: RangeBounds<T>,
{
    match (range.start_bound(), range.end_bound()) {
        (Bound::Included(s), Bound::Included(e))
        | (Bound::Included(s), Bound::Excluded(e))
        | (Bound::Excluded(s), Bound::Included(e)) => {
            if s > e {
                panic!("range start is greater than range end in BTreeMap");
            }
        }
        (Bound::Excluded(s), Bound::Excluded(e)) => match s.cmp(e) {
            Ordering::Greater => panic!("range start is greater than range end in BTreeMap"),
            Ordering::Equal => {
                panic!("range start and end are equal and excluded in BTreeMap")
            }
            Ordering::Less => {}
        },
        _ => {}
    }
}

type RangeEndpoints<'a, K, V> = (LeafRef<'a, K, V>, usize, LeafRef<'a, K, V>, usize);

/// Resolves `range` against `storage` into concrete `(front_leaf, front_idx, back_leaf, back_idx)`
/// endpoints, returning `None` if the matching sub-range is empty.
pub(crate) fn resolve_range_endpoints<'a, K, V, T, R>(
    storage: &'a TreeStorage<K, V>,
    range: &R,
) -> Option<RangeEndpoints<'a, K, V>>
where
    T: Ord + ?Sized,
    K: Borrow<T> + Ord,
    R: RangeBounds<T>,
{
    validate_range_bounds(range);

    if storage.is_empty() {
        return None;
    }

    let (front_leaf, front_idx) = resolve_start_bound(storage, range.start_bound())?;
    let (back_leaf, back_idx) = resolve_end_bound(storage, range.end_bound())?;

    // `front_key > back_key` handles both same-leaf and cross-leaf orderings in O(1).
    let fk = front_leaf.key_at(front_idx);
    let bk = back_leaf.key_at(back_idx - 1);
    if fk.cmp(bk) == Ordering::Greater {
        None
    } else {
        Some((front_leaf, front_idx, back_leaf, back_idx))
    }
}

fn resolve_start_bound<'a, K, V, T>(
    storage: &'a TreeStorage<K, V>,
    bound: Bound<&T>,
) -> Option<(LeafRef<'a, K, V>, usize)>
where
    T: Ord + ?Sized,
    K: Borrow<T> + Ord,
{
    match bound {
        Bound::Unbounded => Some((storage.first_leaf()?, 0)),
        Bound::Included(k) => {
            let (leaf, res) = search_leaf_in(storage, k)?;
            let idx = match res {
                Ok(i) | Err(i) => i,
            };
            if idx < leaf.len() {
                Some((leaf, idx))
            } else {
                leaf.next().map(|next| (next, 0))
            }
        }
        Bound::Excluded(k) => {
            let (leaf, res) = search_leaf_in(storage, k)?;
            let idx = match res {
                Ok(i) => i + 1,
                Err(i) => i,
            };
            if idx < leaf.len() {
                Some((leaf, idx))
            } else {
                leaf.next().map(|next| (next, 0))
            }
        }
    }
}

fn resolve_end_bound<'a, K, V, T>(
    storage: &'a TreeStorage<K, V>,
    bound: Bound<&T>,
) -> Option<(LeafRef<'a, K, V>, usize)>
where
    T: Ord + ?Sized,
    K: Borrow<T> + Ord,
{
    match bound {
        Bound::Unbounded => {
            let last = storage.last_leaf()?;
            Some((last, last.len()))
        }
        Bound::Included(k) => {
            let (leaf, res) = search_leaf_in(storage, k)?;
            let end_idx = match res {
                Ok(i) => i + 1,
                Err(i) => i,
            };
            if end_idx > 0 {
                Some((leaf, end_idx))
            } else {
                let prev = leaf.prev()?;
                Some((prev, prev.len()))
            }
        }
        Bound::Excluded(k) => {
            let (leaf, res) = search_leaf_in(storage, k)?;
            let end_idx = match res {
                Ok(i) | Err(i) => i,
            };
            if end_idx > 0 {
                Some((leaf, end_idx))
            } else {
                let prev = leaf.prev()?;
                Some((prev, prev.len()))
            }
        }
    }
}

impl<K, V> BPlusTreeMap<K, V> {
    /// Constructs a double-ended iterator over a sub-range of elements in the map.
    pub fn range<T, R>(&self, range: R) -> Range<'_, K, V>
    where
        T: Ord + ?Sized,
        K: Borrow<T> + Ord,
        R: RangeBounds<T>,
    {
        let cursor = match resolve_range_endpoints(&self.storage, &range) {
            Some((fl, fi, bl, bi)) => self.storage.cursor_from_refs((fl, fi), (bl, bi)),
            None => LeafCursor::empty(),
        };
        Range { cursor }
    }

    /// Constructs a mutable double-ended iterator over a sub-range of elements in the map.
    pub fn range_mut<T, R>(&mut self, range: R) -> RangeMut<'_, K, V>
    where
        T: Ord + ?Sized,
        K: Borrow<T> + Ord,
        R: RangeBounds<T>,
    {
        let cursor = self
            .storage
            .cursor_mut_with(|s| resolve_range_endpoints(s, &range));
        RangeMut { cursor }
    }
}

/// An iterator over a sub-range of entries in a [`BPlusTreeMap`].
pub struct Range<'a, K, V> {
    cursor: LeafCursor<'a, K, V>,
}

impl<K, V> Clone for Range<'_, K, V> {
    #[inline]
    fn clone(&self) -> Self {
        Self {
            cursor: self.cursor.clone(),
        }
    }
}

impl<K, V> Default for Range<'_, K, V> {
    #[inline]
    fn default() -> Self {
        Self {
            cursor: LeafCursor::empty(),
        }
    }
}

impl<K: fmt::Debug, V: fmt::Debug> fmt::Debug for Range<'_, K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.cursor.fmt_debug_entries(f)
    }
}

impl<'a, K, V> Iterator for Range<'a, K, V> {
    type Item = (&'a K, &'a V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.cursor.next_front()
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[inline]
    fn min(mut self) -> Option<Self::Item>
    where
        Self::Item: Ord,
    {
        self.next()
    }

    #[inline]
    fn max(mut self) -> Option<Self::Item>
    where
        Self::Item: Ord,
    {
        self.next_back()
    }
}

impl<'a, K, V> DoubleEndedIterator for Range<'a, K, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.cursor.next_back()
    }
}

impl<K, V> FusedIterator for Range<'_, K, V> {}

/// A mutable iterator over a sub-range of entries in a [`BPlusTreeMap`].
pub struct RangeMut<'a, K, V> {
    cursor: LeafCursorMut<'a, K, V>,
}

impl<K, V> Default for RangeMut<'_, K, V> {
    #[inline]
    fn default() -> Self {
        Self {
            cursor: LeafCursorMut::empty(),
        }
    }
}

impl<K: fmt::Debug, V: fmt::Debug> fmt::Debug for RangeMut<'_, K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.cursor.fmt_debug_entries(f)
    }
}

impl<'a, K, V> Iterator for RangeMut<'a, K, V> {
    type Item = (&'a K, &'a mut V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        self.cursor.next_front()
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }
}

impl<'a, K, V> DoubleEndedIterator for RangeMut<'a, K, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.cursor.next_back()
    }
}

impl<K, V> FusedIterator for RangeMut<'_, K, V> {}
