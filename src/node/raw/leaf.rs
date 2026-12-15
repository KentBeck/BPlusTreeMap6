//! Low-level `unsafe` operations on `LeafNode` heap blocks (`[LeafHeader | keys | vals]`).

use alloc::alloc::{alloc, handle_alloc_error};
use core::ptr::{self, NonNull};
use core::slice;

use super::{
    BlockDeallocGuard, BranchPtr, LeafHeader, LeafPtr, LeafSpec, SliceDropGuard, leaf_min,
};

/// Namespace of low-level operations on `LeafPtr<K, V>` blocks.
pub(crate) struct LeafNode;

impl LeafNode {
    /// Allocates a new empty `LeafNode` heap block sized for `(K, V)`.
    #[inline]
    pub(crate) fn alloc<K, V>() -> LeafPtr<K, V> {
        let layout = LeafSpec::<K, V>::LAYOUT;
        // SAFETY: `LeafHeader` has non-zero size, so `layout.size() > 0`.
        let raw = unsafe { alloc(layout) };
        let Some(nn) = NonNull::new(raw) else {
            handle_alloc_error(layout);
        };
        let ptr = LeafPtr::from_erased(nn);
        // SAFETY: `ptr` was just allocated with `LeafSpec::LAYOUT` and offset 0 holds `LeafHeader`.
        unsafe {
            ptr.hdr_ptr().write(LeafHeader {
                len: 0,
                parent: None,
                prev: None,
                next: None,
            });
        }
        ptr
    }

    /// Drops all initialized `(K, V)` entries in `ptr` (panic-safely) and frees the block.
    ///
    /// # Safety
    /// `ptr` must have been allocated by `LeafNode::alloc` and must be uniquely owned.
    #[inline]
    pub(crate) unsafe fn dealloc<K, V>(ptr: LeafPtr<K, V>) {
        // SAFETY: Caller guarantees unique ownership of `ptr`.
        let len = unsafe { (*ptr.hdr_ptr()).len as usize };
        // SAFETY: Dropping `0..len` and freeing the allocation.
        unsafe {
            Self::drop_range_and_dealloc(ptr, 0, len);
        }
    }

    /// Drops `keys[start..end]` and `vals[start..end]` (panic-safely) and frees the block.
    ///
    /// # Safety
    /// `ptr` must be uniquely owned, and `start..end` must be the exact initialized range
    /// remaining in `ptr`.
    pub(crate) unsafe fn drop_range_and_dealloc<K, V>(
        ptr: LeafPtr<K, V>,
        start: usize,
        end: usize,
    ) {
        debug_assert!(start <= end && end <= LeafSpec::<K, V>::CAP);
        let _block_guard = BlockDeallocGuard(ptr.base(), LeafSpec::<K, V>::LAYOUT);
        // SAFETY: `ptr` is uniquely owned.
        unsafe {
            (*ptr.hdr_ptr()).len = 0;
        }
        let count = end - start;
        if count == 0 {
            return;
        }
        // SAFETY: `start..end` are initialized and uniquely owned.
        unsafe {
            let keys_ptr = ptr::slice_from_raw_parts_mut(ptr.keys_ptr().add(start), count);
            let vals_ptr = ptr::slice_from_raw_parts_mut(ptr.vals_ptr().add(start), count);
            let _vals_guard = SliceDropGuard(vals_ptr);
            ptr::drop_in_place(keys_ptr);
        }
    }

    #[inline]
    pub(crate) unsafe fn len<K, V>(ptr: LeafPtr<K, V>) -> usize {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).len as usize }
    }

    #[inline]
    pub(crate) unsafe fn is_full<K, V>(ptr: LeafPtr<K, V>) -> bool {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { Self::len(ptr) == LeafSpec::<K, V>::CAP }
    }

    #[inline]
    pub(crate) unsafe fn next<K, V>(ptr: LeafPtr<K, V>) -> Option<LeafPtr<K, V>> {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).next }
    }

    #[inline]
    pub(crate) unsafe fn prev<K, V>(ptr: LeafPtr<K, V>) -> Option<LeafPtr<K, V>> {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).prev }
    }

    #[inline]
    pub(crate) unsafe fn parent<K, V>(ptr: LeafPtr<K, V>) -> Option<BranchPtr<K, V>> {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).parent }
    }

    #[inline]
    pub(crate) unsafe fn keys<'a, K, V>(ptr: LeafPtr<K, V>) -> &'a [K] {
        // SAFETY: Caller guarantees `ptr` is valid for `'a`.
        unsafe {
            let len = Self::len(ptr);
            slice::from_raw_parts(ptr.keys_ptr(), len)
        }
    }

    #[inline]
    pub(crate) unsafe fn key_at<'a, K, V>(ptr: LeafPtr<K, V>, idx: usize) -> &'a K {
        // SAFETY: Caller guarantees `ptr` is valid for `'a` and `idx < len`.
        unsafe {
            debug_assert!(idx < Self::len(ptr));
            &*ptr.keys_ptr().add(idx)
        }
    }

    #[inline]
    pub(crate) unsafe fn val_at<'a, K, V>(ptr: LeafPtr<K, V>, idx: usize) -> &'a V {
        // SAFETY: Caller guarantees `ptr` is valid for `'a` and `idx < len`.
        unsafe {
            debug_assert!(idx < Self::len(ptr));
            &*ptr.vals_ptr().add(idx)
        }
    }

    #[inline]
    pub(crate) unsafe fn val_mut_at<'a, K, V>(ptr: LeafPtr<K, V>, idx: usize) -> &'a mut V {
        // SAFETY: Caller guarantees exclusive access to slot `idx` for `'a`.
        unsafe {
            debug_assert!(idx < Self::len(ptr));
            &mut *ptr.vals_ptr().add(idx)
        }
    }

    #[inline]
    pub(crate) unsafe fn kv_at<'a, K, V>(ptr: LeafPtr<K, V>, idx: usize) -> (&'a K, &'a V) {
        // SAFETY: Caller guarantees `ptr` is valid for `'a` and `idx < len`.
        unsafe {
            debug_assert!(idx < Self::len(ptr));
            (&*ptr.keys_ptr().add(idx), &*ptr.vals_ptr().add(idx))
        }
    }

    #[inline]
    pub(crate) unsafe fn kv_mut_at<'a, K, V>(ptr: LeafPtr<K, V>, idx: usize) -> (&'a K, &'a mut V) {
        // SAFETY: Caller guarantees exclusive access to slot `idx` for `'a`; `keys`/`vals` are disjoint.
        unsafe {
            debug_assert!(idx < Self::len(ptr));
            (&*ptr.keys_ptr().add(idx), &mut *ptr.vals_ptr().add(idx))
        }
    }

    #[inline]
    pub(crate) unsafe fn replace_val<K, V>(ptr: LeafPtr<K, V>, idx: usize, val: V) -> V {
        // SAFETY: Caller guarantees exclusive access to `ptr` and `idx < len`.
        unsafe { core::mem::replace(Self::val_mut_at(ptr, idx), val) }
    }

    /// Copies `count` `(key, val)` slots from `src[src_idx..]` into distinct `dst[dst_idx..]`.
    ///
    /// # Safety
    /// `src` and `dst` must be distinct, exclusively accessible leaves with valid slot ranges.
    #[inline]
    pub(crate) unsafe fn copy_kv_nonoverlapping<K, V>(
        src: LeafPtr<K, V>,
        src_idx: usize,
        dst: LeafPtr<K, V>,
        dst_idx: usize,
        count: usize,
    ) {
        if count > 0 {
            // SAFETY: Distinct leaves and in-bounds slot ranges guaranteed by caller.
            unsafe {
                ptr::copy_nonoverlapping(
                    src.keys_ptr().add(src_idx),
                    dst.keys_ptr().add(dst_idx),
                    count,
                );
                ptr::copy_nonoverlapping(
                    src.vals_ptr().add(src_idx),
                    dst.vals_ptr().add(dst_idx),
                    count,
                );
            }
        }
    }

    /// Shifts `count` `(key, val)` slots within `ptr` from `src_idx` to `dst_idx` (may overlap).
    ///
    /// # Safety
    /// `ptr` must be exclusively accessible with valid in-bounds slot ranges.
    #[inline]
    pub(crate) unsafe fn shift_kv<K, V>(
        ptr: LeafPtr<K, V>,
        src_idx: usize,
        dst_idx: usize,
        count: usize,
    ) {
        if count > 0 {
            // SAFETY: Exclusive access and in-bounds slot ranges guaranteed by caller.
            unsafe {
                ptr::copy(ptr.keys_ptr().add(src_idx), ptr.keys_ptr().add(dst_idx), count);
                ptr::copy(ptr.vals_ptr().add(src_idx), ptr.vals_ptr().add(dst_idx), count);
            }
        }
    }

    /// Inserts `(key, val)` at `idx`, shifting `idx..len` right by 1.
    ///
    /// # Safety
    /// `ptr` must be exclusively accessible with `len < LeafSpec::CAP` and `idx <= len`.
    pub(crate) unsafe fn insert_at<K, V>(ptr: LeafPtr<K, V>, idx: usize, key: K, val: V) {
        // SAFETY: Caller guarantees exclusive access and room in leaf.
        unsafe {
            let len = Self::len(ptr);
            debug_assert!(len < LeafSpec::<K, V>::CAP);
            debug_assert!(idx <= len);
            Self::shift_kv(ptr, idx, idx + 1, len - idx);
            ptr.keys_ptr().add(idx).write(key);
            ptr.vals_ptr().add(idx).write(val);
            (*ptr.hdr_ptr()).len = (len + 1) as u16;
        }
    }

    /// Removes and returns `(K, V)` at `idx`, shifting `idx + 1..len` left by 1.
    ///
    /// # Safety
    /// `ptr` must be exclusively accessible with `idx < len`.
    pub(crate) unsafe fn remove_at<K, V>(ptr: LeafPtr<K, V>, idx: usize) -> (K, V) {
        // SAFETY: Caller guarantees exclusive access and `idx < len`.
        unsafe {
            let len = Self::len(ptr);
            debug_assert!(idx < len);
            let k = ptr.keys_ptr().add(idx).read();
            let v = ptr.vals_ptr().add(idx).read();
            Self::shift_kv(ptr, idx + 1, idx, len - idx - 1);
            (*ptr.hdr_ptr()).len = (len - 1) as u16;
            (k, v)
        }
    }

    /// Splits a full `LeafNode` while inserting `(key, val)` at `idx`.
    /// Returns `(separator_key, new_right_leaf_ptr)` and splices `right` after `self_ptr`.
    ///
    /// Panic-safe: `K::clone` and allocation happen before any raw memory moves.
    ///
    /// # Safety
    /// `self_ptr` must be exclusively accessible and full (`len == LeafSpec::CAP`).
    pub(crate) unsafe fn split_and_insert<K: Clone, V>(
        self_ptr: LeafPtr<K, V>,
        idx: usize,
        key: K,
        val: V,
    ) -> (K, LeafPtr<K, V>) {
        let cap = LeafSpec::<K, V>::CAP;
        let split_at = cap / 2;
        let right_len = (cap + 1) - split_at;

        // SAFETY: Caller guarantees exclusive access to full leaf `self_ptr`.
        unsafe {
            debug_assert_eq!(Self::len(self_ptr), cap);
            debug_assert!(idx <= cap);

            // Clone separator FIRST so any panic leaves `self_ptr` untouched.
            let sep = if idx == split_at {
                key.clone()
            } else if idx < split_at {
                Self::key_at(self_ptr, split_at - 1).clone()
            } else {
                Self::key_at(self_ptr, split_at).clone()
            };

            let right_ptr = Self::alloc::<K, V>();

            if idx < split_at {
                let move_start = split_at - 1;
                debug_assert_eq!(cap - move_start, right_len);
                Self::copy_kv_nonoverlapping(self_ptr, move_start, right_ptr, 0, right_len);
                Self::shift_kv(self_ptr, idx, idx + 1, move_start - idx);
                self_ptr.keys_ptr().add(idx).write(key);
                self_ptr.vals_ptr().add(idx).write(val);
            } else {
                let right_idx = idx - split_at;
                let right_after = cap - idx;
                debug_assert_eq!(right_idx + 1 + right_after, right_len);
                Self::copy_kv_nonoverlapping(self_ptr, split_at, right_ptr, 0, right_idx);
                right_ptr.keys_ptr().add(right_idx).write(key);
                right_ptr.vals_ptr().add(right_idx).write(val);
                Self::copy_kv_nonoverlapping(self_ptr, idx, right_ptr, right_idx + 1, right_after);
            }

            (*self_ptr.hdr_ptr()).len = split_at as u16;
            (*right_ptr.hdr_ptr()).len = right_len as u16;

            // Splice `right_ptr` into the doubly-linked leaf chain right after `self_ptr`.
            let old_next = (*self_ptr.hdr_ptr()).next;
            (*right_ptr.hdr_ptr()).prev = Some(self_ptr);
            (*right_ptr.hdr_ptr()).next = old_next;
            (*self_ptr.hdr_ptr()).next = Some(right_ptr);
            if let Some(next_ptr) = old_next {
                (*next_ptr.hdr_ptr()).prev = Some(right_ptr);
            }

            (sep, right_ptr)
        }
    }

    /// Appends all entries from `right_ptr` onto `left_ptr`, empties `right_ptr`,
    /// and unlinks `right_ptr` from the doubly-linked leaf chain.
    ///
    /// # Safety
    /// `left_ptr` and `right_ptr` must be distinct, exclusively accessible adjacent leaves
    /// with `left.len + right.len <= LeafSpec::CAP`.
    pub(crate) unsafe fn merge_from_right<K, V>(left_ptr: LeafPtr<K, V>, right_ptr: LeafPtr<K, V>) {
        debug_assert_ne!(left_ptr, right_ptr);
        // SAFETY: Distinct, exclusively accessible leaves.
        unsafe {
            let l_len = Self::len(left_ptr);
            let r_len = Self::len(right_ptr);
            debug_assert!(l_len + r_len <= LeafSpec::<K, V>::CAP);

            if r_len > 0 {
                Self::copy_kv_nonoverlapping(right_ptr, 0, left_ptr, l_len, r_len);
                (*left_ptr.hdr_ptr()).len = (l_len + r_len) as u16;
                (*right_ptr.hdr_ptr()).len = 0;
            }

            let after = (*right_ptr.hdr_ptr()).next;
            (*left_ptr.hdr_ptr()).next = after;
            if let Some(after_ptr) = after {
                (*after_ptr.hdr_ptr()).prev = Some(left_ptr);
            }
            (*right_ptr.hdr_ptr()).prev = None;
            (*right_ptr.hdr_ptr()).next = None;
        }
    }

    /// Borrows the last entry from `left_ptr` into the front of `right_ptr`.
    /// Returns the new separator key for the parent `BranchNode`.
    ///
    /// # Safety
    /// `left_ptr` and `right_ptr` must be distinct, exclusively accessible leaves with
    /// `left.len > leaf_min` and `right.len < leaf_cap`.
    pub(crate) unsafe fn borrow_from_left<K: Clone, V>(
        left_ptr: LeafPtr<K, V>,
        right_ptr: LeafPtr<K, V>,
    ) -> K {
        debug_assert_ne!(left_ptr, right_ptr);
        // SAFETY: Distinct, exclusively accessible leaves.
        unsafe {
            let l_len = Self::len(left_ptr);
            debug_assert!(l_len > leaf_min::<K, V>());
            debug_assert!(Self::len(right_ptr) < LeafSpec::<K, V>::CAP);

            let new_sep = Self::key_at(left_ptr, l_len - 1).clone();
            let (k, v) = Self::remove_at(left_ptr, l_len - 1);
            Self::insert_at(right_ptr, 0, k, v);
            new_sep
        }
    }

    /// Borrows the first entry from `right_ptr` into the back of `left_ptr`.
    /// Returns the new separator key for the parent `BranchNode` (the new `right[0]`).
    ///
    /// # Safety
    /// `left_ptr` and `right_ptr` must be distinct, exclusively accessible leaves with
    /// `right.len > leaf_min` and `left.len < leaf_cap`.
    pub(crate) unsafe fn borrow_from_right<K: Clone, V>(
        left_ptr: LeafPtr<K, V>,
        right_ptr: LeafPtr<K, V>,
    ) -> K {
        debug_assert_ne!(left_ptr, right_ptr);
        // SAFETY: Distinct, exclusively accessible leaves.
        unsafe {
            debug_assert!(Self::len(right_ptr) > leaf_min::<K, V>());
            debug_assert!(Self::len(left_ptr) < LeafSpec::<K, V>::CAP);

            let new_sep = Self::key_at(right_ptr, 1).clone();
            let (k, v) = Self::remove_at(right_ptr, 0);
            let l_len = Self::len(left_ptr);
            Self::insert_at(left_ptr, l_len, k, v);
            new_sep
        }
    }
}
