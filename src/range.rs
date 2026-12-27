//! Safe bounded range iterators (`Range`, `RangeMut`) over doubly-linked `LeafNode`s.

use core::borrow::Borrow;
use core::cmp::Ordering;
use core::fmt;
use core::iter::FusedIterator;
use core::ops::{Bound, RangeBounds};

use crate::map::BPlusTreeMap;
use crate::node::{LeafCursor, LeafReference, MutableLeafCursor, RangeEndpoints, TreeStorage};
use crate::search::search_leaf_in;

/// Validates range bounds with the exact panic semantics of [`std::collections::BTreeMap::range`].
pub(crate) fn validate_range_bounds<T, R>(range: &R)
where
    T: Ord + ?Sized,
    R: RangeBounds<T>,
{
    match (range.start_bound(), range.end_bound()) {
        (Bound::Included(start), Bound::Included(end))
        | (Bound::Included(start), Bound::Excluded(end))
        | (Bound::Excluded(start), Bound::Included(end)) => {
            if start > end {
                panic!("range start is greater than range end in BTreeMap");
            }
        }
        (Bound::Excluded(start), Bound::Excluded(end)) => match start.cmp(end) {
            Ordering::Greater => panic!("range start is greater than range end in BTreeMap"),
            Ordering::Equal => {
                panic!("range start and end are equal and excluded in BTreeMap")
            }
            Ordering::Less => {}
        },
        _ => {}
    }
}

/// Resolves `range` against `storage` into concrete `(front_leaf, front_index, back_leaf, back_index)`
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

    let (front_leaf, front_index) = resolve_start_bound(storage, range.start_bound())?;
    let (back_leaf, back_index) = resolve_end_bound(storage, range.end_bound())?;

    // `front_key > back_key` handles both same-leaf and cross-leaf orderings in O(1).
    let front_key = front_leaf.key_at(front_index);
    let back_key = back_leaf.key_at(back_index - 1);
    if front_key.cmp(back_key) == Ordering::Greater {
        None
    } else {
        Some((front_leaf, front_index, back_leaf, back_index))
    }
}

pub(crate) fn resolve_start_bound<'a, K, V, T>(
    storage: &'a TreeStorage<K, V>,
    bound: Bound<&T>,
) -> Option<(LeafReference<'a, K, V>, usize)>
where
    T: Ord + ?Sized,
    K: Borrow<T> + Ord,
{
    let (key, exclusive) = match bound {
        Bound::Unbounded => return Some((storage.first_leaf()?, 0)),
        Bound::Included(key) => (key, false),
        Bound::Excluded(key) => (key, true),
    };
    let (leaf, position) = search_leaf_in(storage, key)?;
    let index = match position {
        Ok(found) => found + usize::from(exclusive),
        Err(insert_at) => insert_at,
    };
    if index < leaf.length() {
        Some((leaf, index))
    } else {
        leaf.next().map(|next| (next, 0))
    }
}

fn resolve_end_bound<'a, K, V, T>(
    storage: &'a TreeStorage<K, V>,
    bound: Bound<&T>,
) -> Option<(LeafReference<'a, K, V>, usize)>
where
    T: Ord + ?Sized,
    K: Borrow<T> + Ord,
{
    let (key, inclusive) = match bound {
        Bound::Unbounded => {
            let last = storage.last_leaf()?;
            return Some((last, last.length()));
        }
        Bound::Included(key) => (key, true),
        Bound::Excluded(key) => (key, false),
    };
    let (leaf, position) = search_leaf_in(storage, key)?;
    let end_index = match position {
        Ok(found) => found + usize::from(inclusive),
        Err(insert_at) => insert_at,
    };
    if end_index > 0 {
        Some((leaf, end_index))
    } else {
        let previous = leaf.previous()?;
        Some((previous, previous.length()))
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
        Range {
            cursor: self
                .storage
                .cursor_with(|storage| resolve_range_endpoints(storage, &range)),
        }
    }

    /// Constructs a mutable double-ended iterator over a sub-range of elements in the map.
    pub fn range_mut<T, R>(&mut self, range: R) -> RangeMut<'_, K, V>
    where
        T: Ord + ?Sized,
        K: Borrow<T> + Ord,
        R: RangeBounds<T>,
    {
        RangeMut {
            cursor: self
                .storage
                .mutable_cursor_with(|storage| resolve_range_endpoints(storage, &range)),
        }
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
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.cursor.format_debug_entries(formatter)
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
    cursor: MutableLeafCursor<'a, K, V>,
}

impl<K, V> Default for RangeMut<'_, K, V> {
    #[inline]
    fn default() -> Self {
        Self {
            cursor: MutableLeafCursor::empty(),
        }
    }
}

impl<K: fmt::Debug, V: fmt::Debug> fmt::Debug for RangeMut<'_, K, V> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.cursor.format_debug_entries(formatter)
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
