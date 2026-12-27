//! Safe bidirectional leaf-chain cursors (`LeafCursor`, `MutableLeafCursor`, `OwnedLeafCursor`).
//!
//! All `unsafe` raw field projections, `Send`/`Sync` markers, and `IntoIter` drop guards
//! live inside this module so `src/iter.rs` and `src/range.rs` remain `#[forbid(unsafe_code)]`.

use core::fmt;
use core::marker::PhantomData;

use super::TreeStorage;
use super::raw::{LeafNode, LeafPointer};

/// Internal bidirectional raw cursor over a contiguous subrange of the doubly-linked leaf chain.
///
/// Compact 5-word representation (kept in registers by LLVM SROA) that caches `front_limit`
/// (`back_index` when `front_leaf == back_leaf`, otherwise `front_leaf.length`) so the hot path
/// of `next_front` performs a single register compare and zero header loads.
struct RawCursor<K, V> {
    front_leaf: Option<LeafPointer<K, V>>,
    back_leaf: Option<LeafPointer<K, V>>,
    front_index: usize,
    front_limit: usize,
    back_index: usize,
}

impl<K, V> Clone for RawCursor<K, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for RawCursor<K, V> {}

impl<K, V> RawCursor<K, V> {
    #[inline]
    const fn empty() -> Self {
        Self {
            front_leaf: None,
            back_leaf: None,
            front_index: 0,
            front_limit: 0,
            back_index: 0,
        }
    }

    #[inline]
    fn from_endpoints(
        front_leaf: LeafPointer<K, V>,
        front_index: usize,
        back_leaf: LeafPointer<K, V>,
        back_index: usize,
    ) -> Self {
        let front_limit = if front_leaf == back_leaf {
            back_index
        } else {
            // SAFETY: `front_leaf` is a valid leaf in the tree.
            unsafe { LeafNode::length(front_leaf) }
        };
        Self {
            front_leaf: Some(front_leaf),
            back_leaf: Some(back_leaf),
            front_index,
            front_limit,
            back_index,
        }
    }

    #[inline]
    fn from_storage(storage: &TreeStorage<K, V>) -> Self {
        match (storage.first_leaf, storage.last_leaf) {
            (Some(first), Some(last)) => {
                // SAFETY: `last` is a valid non-empty leaf in `storage`.
                let back_index = unsafe { LeafNode::length(last) };
                Self::from_endpoints(first, 0, last, back_index)
            }
            _ => Self::empty(),
        }
    }

    #[inline(always)]
    unsafe fn next_front(&mut self) -> Option<(LeafPointer<K, V>, usize)> {
        let front_leaf = self.front_leaf?;
        let index = self.front_index;
        let next_index = index + 1;

        if next_index < self.front_limit {
            self.front_index = next_index;
        } else if Some(front_leaf) == self.back_leaf {
            self.front_leaf = None;
            self.back_leaf = None;
            self.front_index = 0;
            self.front_limit = 0;
            self.back_index = 0;
        } else {
            // SAFETY: `front_leaf != back_leaf`, so `next` is `Some` and non-empty.
            let next_leaf = unsafe { LeafNode::next(front_leaf) };
            self.front_leaf = next_leaf;
            self.front_index = 0;
            self.front_limit = if next_leaf == self.back_leaf {
                self.back_index
            } else {
                match next_leaf {
                    // SAFETY: `leaf` is a valid leaf in the chain.
                    Some(leaf) => unsafe { LeafNode::length(leaf) },
                    None => 0,
                }
            };
        }

        Some((front_leaf, index))
    }

    #[inline(always)]
    unsafe fn next_back(&mut self) -> Option<(LeafPointer<K, V>, usize)> {
        let back_leaf = self.back_leaf?;
        let index = self.back_index - 1;

        if self.front_leaf == Some(back_leaf) {
            if self.front_index == index {
                self.front_leaf = None;
                self.back_leaf = None;
                self.front_index = 0;
                self.front_limit = 0;
                self.back_index = 0;
            } else {
                self.back_index = index;
                self.front_limit = index;
            }
        } else if index == 0 {
            // SAFETY: `front_leaf != back_leaf`, so `previous` is `Some` and non-empty.
            let previous = unsafe { LeafNode::previous(back_leaf) };
            self.back_leaf = previous;
            // SAFETY: `previous` is `Some` and valid.
            self.back_index = match previous {
                Some(leaf) => unsafe { LeafNode::length(leaf) },
                None => 0,
            };
        } else {
            self.back_index = index;
        }

        Some((back_leaf, index))
    }

    unsafe fn format_debug_with<T: fmt::Debug>(
        &self,
        formatter: &mut fmt::Formatter<'_>,
        mut project: impl FnMut(LeafPointer<K, V>, usize) -> T,
    ) -> fmt::Result {
        let mut copy = *self;
        let mut list = formatter.debug_list();
        // SAFETY: Caller guarantees shared read validity for remaining leaves.
        while let Some((leaf, index)) = unsafe { copy.next_front() } {
            list.entry(&project(leaf, index));
        }
        list.finish()
    }
}

/// Shared lifetime-bound cursor yielding `(&'a K, &'a V)`.
pub(crate) struct LeafCursor<'a, K, V> {
    raw: RawCursor<K, V>,
    _marker: PhantomData<&'a (K, V)>,
}

// SAFETY: `LeafCursor` only yields shared references `(&'a K, &'a V)`.
unsafe impl<K: Sync, V: Sync> Send for LeafCursor<'_, K, V> {}
unsafe impl<K: Sync, V: Sync> Sync for LeafCursor<'_, K, V> {}

impl<K, V> Clone for LeafCursor<'_, K, V> {
    #[inline]
    fn clone(&self) -> Self {
        Self {
            raw: self.raw,
            _marker: PhantomData,
        }
    }
}

impl<K, V> Default for LeafCursor<'_, K, V> {
    #[inline]
    fn default() -> Self {
        Self::empty()
    }
}

impl<'a, K, V> LeafCursor<'a, K, V> {
    #[inline]
    pub(crate) const fn empty() -> Self {
        Self {
            raw: RawCursor::empty(),
            _marker: PhantomData,
        }
    }

    #[inline]
    pub(super) fn from_storage(storage: &'a TreeStorage<K, V>) -> Self {
        Self {
            raw: RawCursor::from_storage(storage),
            _marker: PhantomData,
        }
    }

    #[inline]
    pub(super) fn from_endpoints(
        front_leaf: LeafPointer<K, V>,
        front_index: usize,
        back_leaf: LeafPointer<K, V>,
        back_index: usize,
    ) -> Self {
        Self {
            raw: RawCursor::from_endpoints(front_leaf, front_index, back_leaf, back_index),
            _marker: PhantomData,
        }
    }

    #[inline(always)]
    pub(crate) fn next_front(&mut self) -> Option<(&'a K, &'a V)> {
        // SAFETY: All leaves in `self.raw` are valid for `'a`.
        let (leaf, index) = unsafe { self.raw.next_front()? };
        // SAFETY: Shared borrow for `'a`, `index < leaf.length()`.
        Some(unsafe { LeafNode::entry_at(leaf, index) })
    }

    #[inline(always)]
    pub(crate) fn next_back(&mut self) -> Option<(&'a K, &'a V)> {
        // SAFETY: All leaves in `self.raw` are valid for `'a`.
        let (leaf, index) = unsafe { self.raw.next_back()? };
        // SAFETY: Shared borrow for `'a`, `index < leaf.length()`.
        Some(unsafe { LeafNode::entry_at(leaf, index) })
    }

    pub(crate) fn format_debug_entries(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        K: fmt::Debug,
        V: fmt::Debug,
    {
        // SAFETY: `self` holds a shared borrow of the tree's leaves.
        unsafe {
            self.raw
                .format_debug_with(formatter, |leaf, index| LeafNode::entry_at(leaf, index))
        }
    }
}

/// Mutable lifetime-bound cursor yielding `(&'a K, &'a mut V)`.
pub(crate) struct MutableLeafCursor<'a, K, V> {
    raw: RawCursor<K, V>,
    _marker: PhantomData<(&'a K, &'a mut V)>,
}

// SAFETY: `MutableLeafCursor` yields `(&'a K, &'a mut V)`, matching `std::collections::btree_map::IterMut`.
unsafe impl<K: Sync, V: Send> Send for MutableLeafCursor<'_, K, V> {}
unsafe impl<K: Sync, V: Sync> Sync for MutableLeafCursor<'_, K, V> {}

impl<K, V> Default for MutableLeafCursor<'_, K, V> {
    #[inline]
    fn default() -> Self {
        Self::empty()
    }
}

impl<'a, K, V> MutableLeafCursor<'a, K, V> {
    #[inline]
    pub(crate) const fn empty() -> Self {
        Self {
            raw: RawCursor::empty(),
            _marker: PhantomData,
        }
    }

    #[inline]
    pub(super) fn from_storage(storage: &'a mut TreeStorage<K, V>) -> Self {
        Self {
            raw: RawCursor::from_storage(storage),
            _marker: PhantomData,
        }
    }

    #[inline]
    pub(super) fn from_endpoints(
        front_leaf: LeafPointer<K, V>,
        front_index: usize,
        back_leaf: LeafPointer<K, V>,
        back_index: usize,
    ) -> Self {
        Self {
            raw: RawCursor::from_endpoints(front_leaf, front_index, back_leaf, back_index),
            _marker: PhantomData,
        }
    }

    #[inline(always)]
    pub(crate) fn next_front(&mut self) -> Option<(&'a K, &'a mut V)> {
        // SAFETY: All leaves in `self.raw` are valid for `'a`, and each slot is yielded once.
        let (leaf, index) = unsafe { self.raw.next_front()? };
        // SAFETY: `mutable_entry_at` projects disjoint key/value addresses without touching header or other slots.
        Some(unsafe { LeafNode::mutable_entry_at(leaf, index) })
    }

    #[inline(always)]
    pub(crate) fn next_back(&mut self) -> Option<(&'a K, &'a mut V)> {
        // SAFETY: All leaves in `self.raw` are valid for `'a`, and each slot is yielded once.
        let (leaf, index) = unsafe { self.raw.next_back()? };
        // SAFETY: `mutable_entry_at` projects disjoint key/value addresses without touching header or other slots.
        Some(unsafe { LeafNode::mutable_entry_at(leaf, index) })
    }

    pub(crate) fn format_debug_entries(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        K: fmt::Debug,
        V: fmt::Debug,
    {
        // SAFETY: `&self` guarantees no yielded `&mut V` is simultaneously active during `fmt`.
        unsafe {
            self.raw
                .format_debug_with(formatter, |leaf, index| LeafNode::entry_at(leaf, index))
        }
    }

    pub(crate) fn format_debug_values(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        V: fmt::Debug,
    {
        // SAFETY: `&self` guarantees no yielded `&mut V` is simultaneously active during `fmt`.
        unsafe {
            self.raw
                .format_debug_with(formatter, |leaf, index| LeafNode::value_at(leaf, index))
        }
    }
}

/// Owning bidirectional cursor over a doubly-linked `LeafNode` chain (used by `IntoIter`).
pub(crate) struct OwnedLeafCursor<K, V> {
    raw: RawCursor<K, V>,
    length: usize,
    _marker: PhantomData<(K, V)>,
}

// SAFETY: `OwnedLeafCursor<K, V>` owns all remaining `(K, V)` pairs exclusively.
unsafe impl<K: Send, V: Send> Send for OwnedLeafCursor<K, V> {}
unsafe impl<K: Sync, V: Sync> Sync for OwnedLeafCursor<K, V> {}

impl<K, V> Default for OwnedLeafCursor<K, V> {
    #[inline]
    fn default() -> Self {
        Self {
            raw: RawCursor::empty(),
            length: 0,
            _marker: PhantomData,
        }
    }
}

/// Drains and deallocates a chain of uniquely owned leaves from `(current, start)` through
/// `(back, back_index)`, resuming through unwind if dropping a key or value panics.
struct LeafChainDrop<K, V> {
    current: Option<LeafPointer<K, V>>,
    start: usize,
    back: Option<LeafPointer<K, V>>,
    back_index: usize,
}

impl<K, V> LeafChainDrop<K, V> {
    fn drain(&mut self) {
        while let Some(leaf) = self.current {
            let start = self.start;
            self.start = 0;
            let is_back = Some(leaf) == self.back;
            // SAFETY: `leaf` is uniquely owned and still allocated.
            let (next, end) = unsafe {
                if is_back {
                    (None, self.back_index)
                } else {
                    (LeafNode::next(leaf), LeafNode::length(leaf))
                }
            };
            self.current = next;
            // SAFETY: `start..end` are the exact remaining initialized entries in `leaf`.
            unsafe {
                LeafNode::drop_range_and_deallocate(leaf, start, end);
            }
        }
    }
}

impl<K, V> Drop for LeafChainDrop<K, V> {
    fn drop(&mut self) {
        self.drain();
    }
}

impl<K, V> Drop for OwnedLeafCursor<K, V> {
    fn drop(&mut self) {
        self.length = 0;
        let mut chain = LeafChainDrop {
            current: self.raw.front_leaf.take(),
            start: self.raw.front_index,
            back: self.raw.back_leaf.take(),
            back_index: self.raw.back_index,
        };
        chain.drain();
    }
}

impl<K, V> OwnedLeafCursor<K, V> {
    #[inline]
    pub(super) fn from_parts(
        first_leaf: Option<LeafPointer<K, V>>,
        last_leaf: Option<LeafPointer<K, V>>,
        length: usize,
    ) -> Self {
        let raw = match (first_leaf, last_leaf) {
            (Some(first), Some(last)) => {
                // SAFETY: `last` is valid and owned by the caller.
                let back_index = unsafe { LeafNode::length(last) };
                RawCursor::from_endpoints(first, 0, last, back_index)
            }
            _ => RawCursor::empty(),
        };
        Self {
            raw,
            length,
            _marker: PhantomData,
        }
    }

    #[inline]
    pub(crate) fn length(&self) -> usize {
        self.length
    }

    #[inline]
    pub(crate) fn next_front(&mut self) -> Option<(K, V)> {
        // SAFETY: All remaining leaves are uniquely owned by `self`.
        let (front_leaf, index) = unsafe { self.raw.next_front()? };
        // SAFETY: `index` is initialized and uniquely owned by `self`; `next_front` does not free `front_leaf`.
        let entry = unsafe {
            (
                front_leaf.keys_pointer().add(index).read(),
                front_leaf.values_pointer().add(index).read(),
            )
        };
        self.length -= 1;
        if self.raw.front_leaf != Some(front_leaf) {
            // SAFETY: `RawCursor::next_front` moved past `front_leaf`, so all entries have been moved out.
            unsafe {
                LeafNode::drop_range_and_deallocate(front_leaf, 0, 0);
            }
        }
        Some(entry)
    }

    #[inline]
    pub(crate) fn next_back(&mut self) -> Option<(K, V)> {
        // SAFETY: All remaining leaves are uniquely owned by `self`.
        let (back_leaf, index) = unsafe { self.raw.next_back()? };
        // SAFETY: `index` is initialized and uniquely owned by `self`; `next_back` does not free `back_leaf`.
        let entry = unsafe {
            (
                back_leaf.keys_pointer().add(index).read(),
                back_leaf.values_pointer().add(index).read(),
            )
        };
        self.length -= 1;
        if self.raw.back_leaf != Some(back_leaf) {
            // SAFETY: `RawCursor::next_back` moved past `back_leaf`, so all entries have been moved out.
            unsafe {
                LeafNode::drop_range_and_deallocate(back_leaf, 0, 0);
            }
        }
        Some(entry)
    }

    pub(crate) fn format_debug_entries(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        K: fmt::Debug,
        V: fmt::Debug,
    {
        // SAFETY: Remaining entries are initialized and uniquely owned by `self`.
        unsafe {
            self.raw
                .format_debug_with(formatter, |leaf, index| LeafNode::entry_at(leaf, index))
        }
    }

    pub(crate) fn format_debug_keys(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        K: fmt::Debug,
    {
        // SAFETY: Remaining entries are initialized and uniquely owned by `self`.
        unsafe {
            self.raw
                .format_debug_with(formatter, |leaf, index| LeafNode::key_at(leaf, index))
        }
    }

    pub(crate) fn format_debug_values(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        V: fmt::Debug,
    {
        // SAFETY: Remaining entries are initialized and uniquely owned by `self`.
        unsafe {
            self.raw
                .format_debug_with(formatter, |leaf, index| LeafNode::value_at(leaf, index))
        }
    }
}
