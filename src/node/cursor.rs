//! Safe bidirectional leaf-chain cursors (`LeafCursor`, `LeafCursorMut`, `OwnedLeafCursor`).
//!
//! All `unsafe` raw field projections, `Send`/`Sync` markers, and `IntoIter` drop guards
//! live inside this module so `src/iter.rs` and `src/range.rs` remain `#[forbid(unsafe_code)]`.

use core::fmt;
use core::marker::PhantomData;

use super::TreeStorage;
use super::raw::{LeafNode, LeafPtr};

/// Internal bidirectional raw cursor over a contiguous subrange of the doubly-linked leaf chain.
///
/// Compact 5-word representation (kept in registers by LLVM SROA) that caches `front_limit`
/// (`back_idx` when `front_leaf == back_leaf`, otherwise `front_leaf.len`) so the hot path
/// of `next_front` performs a single register compare and zero header loads.
struct RawCursor<K, V> {
    front_leaf: Option<LeafPtr<K, V>>,
    back_leaf: Option<LeafPtr<K, V>>,
    front_idx: usize,
    front_limit: usize,
    back_idx: usize,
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
            front_idx: 0,
            front_limit: 0,
            back_idx: 0,
        }
    }

    #[inline]
    fn from_endpoints(
        front_leaf: LeafPtr<K, V>,
        front_idx: usize,
        back_leaf: LeafPtr<K, V>,
        back_idx: usize,
    ) -> Self {
        let front_limit = if front_leaf == back_leaf {
            back_idx
        } else {
            // SAFETY: `front_leaf` is a valid leaf in the tree.
            unsafe { LeafNode::len(front_leaf) }
        };
        Self {
            front_leaf: Some(front_leaf),
            back_leaf: Some(back_leaf),
            front_idx,
            front_limit,
            back_idx,
        }
    }

    #[inline]
    fn from_storage(storage: &TreeStorage<K, V>) -> Self {
        match (storage.first_leaf, storage.last_leaf) {
            (Some(first), Some(last)) => {
                // SAFETY: `last` is a valid non-empty leaf in `storage`.
                let back_idx = unsafe { LeafNode::len(last) };
                Self::from_endpoints(first, 0, last, back_idx)
            }
            _ => Self::empty(),
        }
    }

    #[inline(always)]
    unsafe fn next_front(&mut self) -> Option<(LeafPtr<K, V>, usize)> {
        let f_ptr = self.front_leaf?;
        let idx = self.front_idx;
        let next_idx = idx + 1;

        if next_idx < self.front_limit {
            self.front_idx = next_idx;
        } else if Some(f_ptr) == self.back_leaf {
            self.front_leaf = None;
            self.back_leaf = None;
            self.front_idx = 0;
            self.front_limit = 0;
            self.back_idx = 0;
        } else {
            // SAFETY: `f_ptr != back_leaf`, so `next` is `Some` and non-empty.
            let next_leaf = unsafe { LeafNode::next(f_ptr) };
            self.front_leaf = next_leaf;
            self.front_idx = 0;
            self.front_limit = if next_leaf == self.back_leaf {
                self.back_idx
            } else {
                match next_leaf {
                    // SAFETY: `n` is a valid leaf in the chain.
                    Some(n) => unsafe { LeafNode::len(n) },
                    None => 0,
                }
            };
        }

        Some((f_ptr, idx))
    }

    #[inline(always)]
    unsafe fn next_back(&mut self) -> Option<(LeafPtr<K, V>, usize)> {
        let b_ptr = self.back_leaf?;
        let idx = self.back_idx - 1;

        if self.front_leaf == Some(b_ptr) {
            if self.front_idx == idx {
                self.front_leaf = None;
                self.back_leaf = None;
                self.front_idx = 0;
                self.front_limit = 0;
                self.back_idx = 0;
            } else {
                self.back_idx = idx;
                self.front_limit = idx;
            }
        } else if idx == 0 {
            // SAFETY: `front_leaf != back_leaf`, so `prev` is `Some` and non-empty.
            let prev = unsafe { LeafNode::prev(b_ptr) };
            self.back_leaf = prev;
            // SAFETY: `prev` is `Some` and valid.
            self.back_idx = match prev {
                Some(p) => unsafe { LeafNode::len(p) },
                None => 0,
            };
        } else {
            self.back_idx = idx;
        }

        Some((b_ptr, idx))
    }

    unsafe fn fmt_debug_entries(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        K: fmt::Debug,
        V: fmt::Debug,
    {
        let mut copy = *self;
        let mut list = f.debug_list();
        // SAFETY: Caller guarantees shared read validity for remaining leaves.
        while let Some((ptr, idx)) = unsafe { copy.next_front() } {
            let kv = unsafe { LeafNode::kv_at(ptr, idx) };
            list.entry(&kv);
        }
        list.finish()
    }

    unsafe fn fmt_debug_keys(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        K: fmt::Debug,
    {
        let mut copy = *self;
        let mut list = f.debug_list();
        // SAFETY: Caller guarantees shared read validity for remaining leaves.
        while let Some((ptr, idx)) = unsafe { copy.next_front() } {
            let k = unsafe { LeafNode::key_at(ptr, idx) };
            list.entry(&k);
        }
        list.finish()
    }

    unsafe fn fmt_debug_values(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        V: fmt::Debug,
    {
        let mut copy = *self;
        let mut list = f.debug_list();
        // SAFETY: Caller guarantees shared read validity for remaining leaves.
        while let Some((ptr, idx)) = unsafe { copy.next_front() } {
            let v = unsafe { LeafNode::val_at(ptr, idx) };
            list.entry(&v);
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
        front_leaf: LeafPtr<K, V>,
        front_idx: usize,
        back_leaf: LeafPtr<K, V>,
        back_idx: usize,
    ) -> Self {
        Self {
            raw: RawCursor::from_endpoints(front_leaf, front_idx, back_leaf, back_idx),
            _marker: PhantomData,
        }
    }

    #[inline(always)]
    pub(crate) fn next_front(&mut self) -> Option<(&'a K, &'a V)> {
        // SAFETY: All leaves in `self.raw` are valid for `'a`.
        let (ptr, idx) = unsafe { self.raw.next_front()? };
        // SAFETY: Shared borrow for `'a`, `idx < leaf.len()`.
        Some(unsafe { LeafNode::kv_at(ptr, idx) })
    }

    #[inline(always)]
    pub(crate) fn next_back(&mut self) -> Option<(&'a K, &'a V)> {
        // SAFETY: All leaves in `self.raw` are valid for `'a`.
        let (ptr, idx) = unsafe { self.raw.next_back()? };
        // SAFETY: Shared borrow for `'a`, `idx < leaf.len()`.
        Some(unsafe { LeafNode::kv_at(ptr, idx) })
    }

    pub(crate) fn fmt_debug_entries(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        K: fmt::Debug,
        V: fmt::Debug,
    {
        // SAFETY: `self` holds a shared borrow of the tree's leaves.
        unsafe { self.raw.fmt_debug_entries(f) }
    }
}

/// Mutable lifetime-bound cursor yielding `(&'a K, &'a mut V)`.
pub(crate) struct LeafCursorMut<'a, K, V> {
    raw: RawCursor<K, V>,
    _marker: PhantomData<(&'a K, &'a mut V)>,
}

// SAFETY: `LeafCursorMut` yields `(&'a K, &'a mut V)`, matching `std::collections::btree_map::IterMut`.
unsafe impl<K: Sync, V: Send> Send for LeafCursorMut<'_, K, V> {}
unsafe impl<K: Sync, V: Sync> Sync for LeafCursorMut<'_, K, V> {}

impl<K, V> Default for LeafCursorMut<'_, K, V> {
    #[inline]
    fn default() -> Self {
        Self::empty()
    }
}

impl<'a, K, V> LeafCursorMut<'a, K, V> {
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
        front_leaf: LeafPtr<K, V>,
        front_idx: usize,
        back_leaf: LeafPtr<K, V>,
        back_idx: usize,
    ) -> Self {
        Self {
            raw: RawCursor::from_endpoints(front_leaf, front_idx, back_leaf, back_idx),
            _marker: PhantomData,
        }
    }

    #[inline(always)]
    pub(crate) fn next_front(&mut self) -> Option<(&'a K, &'a mut V)> {
        // SAFETY: All leaves in `self.raw` are valid for `'a`, and each slot is yielded once.
        let (ptr, idx) = unsafe { self.raw.next_front()? };
        // SAFETY: `kv_mut_at` projects disjoint key/value addresses without touching header or other slots.
        Some(unsafe { LeafNode::kv_mut_at(ptr, idx) })
    }

    #[inline(always)]
    pub(crate) fn next_back(&mut self) -> Option<(&'a K, &'a mut V)> {
        // SAFETY: All leaves in `self.raw` are valid for `'a`, and each slot is yielded once.
        let (ptr, idx) = unsafe { self.raw.next_back()? };
        // SAFETY: `kv_mut_at` projects disjoint key/value addresses without touching header or other slots.
        Some(unsafe { LeafNode::kv_mut_at(ptr, idx) })
    }

    pub(crate) fn fmt_debug_entries(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        K: fmt::Debug,
        V: fmt::Debug,
    {
        // SAFETY: `&self` guarantees no yielded `&mut V` is simultaneously active during `fmt`.
        unsafe { self.raw.fmt_debug_entries(f) }
    }

    pub(crate) fn fmt_debug_values(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        V: fmt::Debug,
    {
        // SAFETY: `&self` guarantees no yielded `&mut V` is simultaneously active during `fmt`.
        unsafe { self.raw.fmt_debug_values(f) }
    }
}

/// Owning bidirectional cursor over a doubly-linked `LeafNode` chain (used by `IntoIter`).
pub(crate) struct OwnedLeafCursor<K, V> {
    raw: RawCursor<K, V>,
    len: usize,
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
            len: 0,
            _marker: PhantomData,
        }
    }
}

impl<K, V> Drop for OwnedLeafCursor<K, V> {
    fn drop(&mut self) {
        struct ChainGuard<K, V> {
            curr: Option<LeafPtr<K, V>>,
            back: Option<LeafPtr<K, V>>,
            back_idx: usize,
        }

        impl<K, V> ChainGuard<K, V> {
            fn drop_remaining(&mut self) {
                while let Some(leaf_ptr) = self.curr {
                    let is_back = Some(leaf_ptr) == self.back;
                    // SAFETY: `leaf_ptr` is uniquely owned and still allocated.
                    let (next, end) = unsafe {
                        let next = if is_back {
                            None
                        } else {
                            LeafNode::next(leaf_ptr)
                        };
                        let end = if is_back {
                            self.back_idx
                        } else {
                            LeafNode::len(leaf_ptr)
                        };
                        (next, end)
                    };
                    self.curr = next;
                    // SAFETY: `0..end` are the exact remaining initialized entries in `leaf_ptr`.
                    unsafe {
                        LeafNode::drop_range_and_dealloc(leaf_ptr, 0, end);
                    }
                }
            }
        }

        impl<K, V> Drop for ChainGuard<K, V> {
            fn drop(&mut self) {
                self.drop_remaining();
            }
        }

        let Some(first) = self.raw.front_leaf.take() else {
            return;
        };
        let back = self.raw.back_leaf.take();
        let first_start = self.raw.front_idx;
        let back_idx = self.raw.back_idx;
        self.len = 0;

        let is_single = Some(first) == back;
        // SAFETY: `first` is uniquely owned by `self`.
        let (second, first_end) = unsafe {
            if is_single {
                (None, back_idx)
            } else {
                (LeafNode::next(first), LeafNode::len(first))
            }
        };

        let mut rest_guard = ChainGuard {
            curr: second,
            back,
            back_idx,
        };

        // SAFETY: `first_start..first_end` are the exact remaining initialized entries in `first`.
        unsafe {
            LeafNode::drop_range_and_dealloc(first, first_start, first_end);
        }
        rest_guard.drop_remaining();
    }
}

impl<K, V> OwnedLeafCursor<K, V> {
    #[inline]
    pub(super) fn from_parts(
        first_leaf: Option<LeafPtr<K, V>>,
        last_leaf: Option<LeafPtr<K, V>>,
        len: usize,
    ) -> Self {
        let raw = match (first_leaf, last_leaf) {
            (Some(first), Some(last)) => {
                // SAFETY: `last` is valid and owned by the caller.
                let back_idx = unsafe { LeafNode::len(last) };
                RawCursor::from_endpoints(first, 0, last, back_idx)
            }
            _ => RawCursor::empty(),
        };
        Self {
            raw,
            len,
            _marker: PhantomData,
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) fn next_front(&mut self) -> Option<(K, V)> {
        let f_ptr = self.raw.front_leaf?;
        let idx = self.raw.front_idx;
        // SAFETY: `idx` is initialized and uniquely owned by `self`.
        let kv = unsafe { (f_ptr.keys_ptr().add(idx).read(), f_ptr.vals_ptr().add(idx).read()) };
        let next_idx = idx + 1;
        self.len -= 1;

        if next_idx < self.raw.front_limit {
            self.raw.front_idx = next_idx;
        } else if Some(f_ptr) == self.raw.back_leaf {
            self.raw = RawCursor::empty();
            // SAFETY: All elements of `f_ptr` have been moved out.
            unsafe {
                LeafNode::drop_range_and_dealloc(f_ptr, 0, 0);
            }
        } else {
            // SAFETY: `f_ptr != back_leaf`, so `next` is `Some`.
            let next_leaf = unsafe { LeafNode::next(f_ptr) };
            self.raw.front_leaf = next_leaf;
            self.raw.front_idx = 0;
            self.raw.front_limit = if next_leaf == self.raw.back_leaf {
                self.raw.back_idx
            } else {
                match next_leaf {
                    // SAFETY: `n` is valid and owned by `self`.
                    Some(n) => unsafe { LeafNode::len(n) },
                    None => 0,
                }
            };
            // SAFETY: All elements of `f_ptr` have been moved out.
            unsafe {
                LeafNode::drop_range_and_dealloc(f_ptr, 0, 0);
            }
        }

        Some(kv)
    }

    #[inline]
    pub(crate) fn next_back(&mut self) -> Option<(K, V)> {
        let b_ptr = self.raw.back_leaf?;
        let idx = self.raw.back_idx - 1;
        // SAFETY: `idx` is initialized and uniquely owned by `self`.
        let kv = unsafe { (b_ptr.keys_ptr().add(idx).read(), b_ptr.vals_ptr().add(idx).read()) };
        self.len -= 1;

        if self.raw.front_leaf == Some(b_ptr) {
            if self.raw.front_idx == idx {
                self.raw = RawCursor::empty();
                // SAFETY: All elements of `b_ptr` have been moved out.
                unsafe {
                    LeafNode::drop_range_and_dealloc(b_ptr, 0, 0);
                }
            } else {
                self.raw.back_idx = idx;
                self.raw.front_limit = idx;
            }
        } else if idx == 0 {
            // SAFETY: `front_leaf != b_ptr`, so `prev` is `Some`.
            let prev_leaf = unsafe { LeafNode::prev(b_ptr) };
            self.raw.back_leaf = prev_leaf;
            // SAFETY: `prev_leaf` is `Some` and valid.
            self.raw.back_idx = match prev_leaf {
                Some(p) => unsafe { LeafNode::len(p) },
                None => 0,
            };
            // SAFETY: All elements of `b_ptr` have been moved out.
            unsafe {
                LeafNode::drop_range_and_dealloc(b_ptr, 0, 0);
            }
        } else {
            self.raw.back_idx = idx;
        }

        Some(kv)
    }

    pub(crate) fn fmt_debug_entries(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        K: fmt::Debug,
        V: fmt::Debug,
    {
        // SAFETY: Remaining entries are initialized and uniquely owned by `self`.
        unsafe { self.raw.fmt_debug_entries(f) }
    }

    pub(crate) fn fmt_debug_keys(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        K: fmt::Debug,
    {
        // SAFETY: Remaining entries are initialized and uniquely owned by `self`.
        unsafe { self.raw.fmt_debug_keys(f) }
    }

    pub(crate) fn fmt_debug_values(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result
    where
        V: fmt::Debug,
    {
        // SAFETY: Remaining entries are initialized and uniquely owned by `self`.
        unsafe { self.raw.fmt_debug_values(f) }
    }
}
