//! Low-level `unsafe` operations on `LeafNode` heap blocks (`[LeafHeader | keys | values]`).

use alloc::alloc::{alloc, handle_alloc_error};
use core::borrow::Borrow;
use core::cmp::Ordering;
use core::ptr::{self, NonNull};
use core::slice;

use super::{
    BlockDeallocateGuard, LeafHeader, LeafLayout, LeafPointer, SliceDropGuard, leaf_capacity,
    leaf_minimum,
};

/// Namespace of low-level operations on `LeafPointer<K, V>` blocks.
pub(crate) struct LeafNode;

impl LeafNode {
    /// Allocates a new empty `LeafNode` heap block sized for `(K, V)`.
    #[inline]
    pub(crate) fn allocate<K, V>() -> LeafPointer<K, V> {
        let layout = LeafLayout::<K, V>::LAYOUT;
        // SAFETY: `LeafHeader` has non-zero size, so `layout.size() > 0`.
        let raw = unsafe { alloc(layout) };
        let Some(non_null) = NonNull::new(raw) else {
            handle_alloc_error(layout);
        };
        let leaf = LeafPointer::from_erased(non_null);
        // SAFETY: `leaf` was just allocated with `LeafLayout::LAYOUT` and offset 0 holds `LeafHeader`.
        unsafe {
            leaf.header_pointer().write(LeafHeader {
                length: 0,
                previous: None,
                next: None,
            });
        }
        leaf
    }

    /// Drops all initialized `(K, V)` entries in `leaf` (panic-safely) and frees the block.
    ///
    /// # Safety
    /// `leaf` must have been allocated by `LeafNode::allocate` and must be uniquely owned.
    #[inline]
    pub(crate) unsafe fn deallocate<K, V>(leaf: LeafPointer<K, V>) {
        // SAFETY: Caller guarantees unique ownership of `leaf`.
        let length = unsafe { (*leaf.header_pointer()).length as usize };
        // SAFETY: Dropping `0..length` and freeing the allocation.
        unsafe {
            Self::drop_range_and_deallocate(leaf, 0, length);
        }
    }

    /// Drops `keys[start..end]` and `values[start..end]` (panic-safely) and frees the block.
    ///
    /// # Safety
    /// `leaf` must be uniquely owned, and `start..end` must be the exact initialized range
    /// remaining in `leaf`.
    pub(crate) unsafe fn drop_range_and_deallocate<K, V>(
        leaf: LeafPointer<K, V>,
        start: usize,
        end: usize,
    ) {
        debug_assert!(start <= end && end <= LeafLayout::<K, V>::CAPACITY);
        let _block_guard = BlockDeallocateGuard(leaf.base(), LeafLayout::<K, V>::LAYOUT);
        // SAFETY: `leaf` is uniquely owned.
        unsafe {
            (*leaf.header_pointer()).length = 0;
        }
        let count = end - start;
        if count == 0 {
            return;
        }
        // SAFETY: `start..end` are initialized and uniquely owned.
        unsafe {
            let keys_slice = ptr::slice_from_raw_parts_mut(leaf.keys_pointer().add(start), count);
            let values_slice =
                ptr::slice_from_raw_parts_mut(leaf.values_pointer().add(start), count);
            let _values_guard = SliceDropGuard(values_slice);
            ptr::drop_in_place(keys_slice);
        }
    }

    #[inline]
    pub(crate) unsafe fn length<K, V>(leaf: LeafPointer<K, V>) -> usize {
        // SAFETY: Caller guarantees `leaf` is valid.
        unsafe { (*leaf.header_pointer()).length as usize }
    }

    #[inline]
    pub(crate) unsafe fn is_full<K, V>(leaf: LeafPointer<K, V>) -> bool {
        // SAFETY: Caller guarantees `leaf` is valid.
        unsafe { Self::length(leaf) == LeafLayout::<K, V>::CAPACITY }
    }

    #[inline]
    pub(crate) unsafe fn next<K, V>(leaf: LeafPointer<K, V>) -> Option<LeafPointer<K, V>> {
        // SAFETY: Caller guarantees `leaf` is valid.
        unsafe { (*leaf.header_pointer()).next }
    }

    #[inline]
    pub(crate) unsafe fn previous<K, V>(leaf: LeafPointer<K, V>) -> Option<LeafPointer<K, V>> {
        // SAFETY: Caller guarantees `leaf` is valid.
        unsafe { (*leaf.header_pointer()).previous }
    }

    /// Links `left` and `right` as adjacent siblings in the doubly-linked leaf chain.
    ///
    /// # Safety
    /// `left` and `right` must be distinct, exclusively accessible leaves.
    #[inline]
    pub(crate) unsafe fn link<K, V>(left: LeafPointer<K, V>, right: LeafPointer<K, V>) {
        debug_assert_ne!(left, right);
        // SAFETY: Caller guarantees exclusive access to both distinct leaves.
        unsafe {
            (*left.header_pointer()).next = Some(right);
            (*right.header_pointer()).previous = Some(left);
        }
    }

    /// Clears `leaf`'s `previous` sibling link.
    ///
    /// # Safety
    /// `leaf` must be exclusively accessible.
    #[inline]
    pub(crate) unsafe fn detach_previous<K, V>(leaf: LeafPointer<K, V>) {
        // SAFETY: Caller guarantees exclusive access to `leaf`.
        unsafe {
            (*leaf.header_pointer()).previous = None;
        }
    }

    /// Clears `leaf`'s `next` sibling link.
    ///
    /// # Safety
    /// `leaf` must be exclusively accessible.
    #[inline]
    pub(crate) unsafe fn detach_next<K, V>(leaf: LeafPointer<K, V>) {
        // SAFETY: Caller guarantees exclusive access to `leaf`.
        unsafe {
            (*leaf.header_pointer()).next = None;
        }
    }

    #[inline]
    pub(crate) unsafe fn keys<'a, K, V>(leaf: LeafPointer<K, V>) -> &'a [K] {
        // SAFETY: Caller guarantees `leaf` is valid for `'a`.
        unsafe {
            let length = Self::length(leaf);
            slice::from_raw_parts(leaf.keys_pointer(), length)
        }
    }

    /// Searches `leaf`'s sorted keys using a custom comparator (`key.cmp(target)`).
    #[inline]
    pub(crate) unsafe fn search_by<K, V>(
        leaf: LeafPointer<K, V>,
        mut compare: impl FnMut(&K) -> Ordering,
    ) -> Result<usize, usize> {
        // SAFETY: Caller guarantees `leaf` is valid for shared reads.
        let keys = unsafe { Self::keys(leaf) };
        let index = keys.partition_point(|key| compare(key) == Ordering::Less);
        if index < keys.len() && compare(&keys[index]) == Ordering::Equal {
            Ok(index)
        } else {
            Err(index)
        }
    }

    /// Searches `leaf`'s sorted keys for `target` using `Ord::cmp`.
    #[inline]
    pub(crate) unsafe fn search<K, Q, V>(leaf: LeafPointer<K, V>, target: &Q) -> Result<usize, usize>
    where
        K: Borrow<Q> + Ord,
        Q: Ord + ?Sized,
    {
        // SAFETY: Caller guarantees `leaf` is valid for shared reads.
        unsafe { Self::search_by(leaf, |key| key.borrow().cmp(target)) }
    }

    #[inline]
    pub(crate) unsafe fn key_at<'a, K, V>(leaf: LeafPointer<K, V>, index: usize) -> &'a K {
        // SAFETY: Caller guarantees `leaf` is valid for `'a` and `index < length`.
        unsafe {
            debug_assert!(index < Self::length(leaf));
            &*leaf.keys_pointer().add(index)
        }
    }

    #[inline]
    pub(crate) unsafe fn value_at<'a, K, V>(leaf: LeafPointer<K, V>, index: usize) -> &'a V {
        // SAFETY: Caller guarantees `leaf` is valid for `'a` and `index < length`.
        unsafe {
            debug_assert!(index < Self::length(leaf));
            &*leaf.values_pointer().add(index)
        }
    }

    #[inline]
    pub(crate) unsafe fn mutable_value_at<'a, K, V>(
        leaf: LeafPointer<K, V>,
        index: usize,
    ) -> &'a mut V {
        // SAFETY: Caller guarantees exclusive access to slot `index` for `'a`.
        unsafe {
            debug_assert!(index < Self::length(leaf));
            &mut *leaf.values_pointer().add(index)
        }
    }

    #[inline]
    pub(crate) unsafe fn entry_at<'a, K, V>(leaf: LeafPointer<K, V>, index: usize) -> (&'a K, &'a V) {
        // SAFETY: Caller guarantees `leaf` is valid for `'a` and `index < length`.
        unsafe {
            debug_assert!(index < Self::length(leaf));
            (
                &*leaf.keys_pointer().add(index),
                &*leaf.values_pointer().add(index),
            )
        }
    }

    #[inline]
    pub(crate) unsafe fn mutable_entry_at<'a, K, V>(
        leaf: LeafPointer<K, V>,
        index: usize,
    ) -> (&'a K, &'a mut V) {
        // SAFETY: Caller guarantees exclusive access to slot `index` for `'a`; `keys`/`values` are disjoint.
        unsafe {
            debug_assert!(index < Self::length(leaf));
            (
                &*leaf.keys_pointer().add(index),
                &mut *leaf.values_pointer().add(index),
            )
        }
    }

    #[inline]
    pub(crate) unsafe fn replace_value<K, V>(
        leaf: LeafPointer<K, V>,
        index: usize,
        value: V,
    ) -> V {
        // SAFETY: Caller guarantees exclusive access to `leaf` and `index < length`.
        unsafe { core::mem::replace(Self::mutable_value_at(leaf, index), value) }
    }

    /// Moves `(K, V)` out of slot `index` without shifting remaining entries or updating `length`.
    ///
    /// Used by `OwnedLeafCursor` when draining a leaf slot by slot.
    ///
    /// # Safety
    /// `leaf` must be uniquely owned, `index < length`, and slot `index` must not be read or
    /// dropped again.
    #[inline]
    pub(crate) unsafe fn read_entry_at<K, V>(leaf: LeafPointer<K, V>, index: usize) -> (K, V) {
        // SAFETY: Caller guarantees unique ownership and that slot `index` is initialized.
        unsafe {
            debug_assert!(index < Self::length(leaf));
            (
                leaf.keys_pointer().add(index).read(),
                leaf.values_pointer().add(index).read(),
            )
        }
    }

    /// Copies `count` `(key, value)` slots from `source[source_index..]` into distinct
    /// `destination[destination_index..]`.
    ///
    /// # Safety
    /// `source` and `destination` must be distinct, exclusively accessible leaves with valid slot ranges.
    #[inline]
    unsafe fn copy_entries_nonoverlapping<K, V>(
        source: LeafPointer<K, V>,
        source_index: usize,
        destination: LeafPointer<K, V>,
        destination_index: usize,
        count: usize,
    ) {
        if count > 0 {
            // SAFETY: Distinct leaves and in-bounds slot ranges guaranteed by caller.
            unsafe {
                ptr::copy_nonoverlapping(
                    source.keys_pointer().add(source_index),
                    destination.keys_pointer().add(destination_index),
                    count,
                );
                ptr::copy_nonoverlapping(
                    source.values_pointer().add(source_index),
                    destination.values_pointer().add(destination_index),
                    count,
                );
            }
        }
    }

    /// Shifts `count` `(key, value)` slots within `leaf` from `source_index` to `destination_index`
    /// (ranges may overlap).
    ///
    /// # Safety
    /// `leaf` must be exclusively accessible with valid in-bounds slot ranges.
    #[inline]
    unsafe fn shift_entries<K, V>(
        leaf: LeafPointer<K, V>,
        source_index: usize,
        destination_index: usize,
        count: usize,
    ) {
        if count > 0 {
            // SAFETY: Exclusive access and in-bounds slot ranges guaranteed by caller.
            unsafe {
                ptr::copy(
                    leaf.keys_pointer().add(source_index),
                    leaf.keys_pointer().add(destination_index),
                    count,
                );
                ptr::copy(
                    leaf.values_pointer().add(source_index),
                    leaf.values_pointer().add(destination_index),
                    count,
                );
            }
        }
    }

    /// Appends `(key, value)` to the end of a non-full `leaf` without shifting.
    ///
    /// # Safety
    /// `leaf` must be exclusively accessible with `length < LeafLayout::CAPACITY`.
    #[inline]
    pub(crate) unsafe fn push_back<K, V>(leaf: LeafPointer<K, V>, key: K, value: V) {
        // SAFETY: Caller guarantees exclusive access and room in `leaf`.
        unsafe {
            let length = Self::length(leaf);
            debug_assert!(length < LeafLayout::<K, V>::CAPACITY);
            leaf.keys_pointer().add(length).write(key);
            leaf.values_pointer().add(length).write(value);
            (*leaf.header_pointer()).length = (length + 1) as u16;
        }
    }

    /// Inserts `(key, value)` at `index`, shifting `index..length` right by 1.
    ///
    /// # Safety
    /// `leaf` must be exclusively accessible with `length < LeafLayout::CAPACITY` and `index <= length`.
    pub(crate) unsafe fn insert_at<K, V>(
        leaf: LeafPointer<K, V>,
        index: usize,
        key: K,
        value: V,
    ) {
        // SAFETY: Caller guarantees exclusive access and room in leaf.
        unsafe {
            let length = Self::length(leaf);
            debug_assert!(length < LeafLayout::<K, V>::CAPACITY);
            debug_assert!(index <= length);
            Self::shift_entries(leaf, index, index + 1, length - index);
            leaf.keys_pointer().add(index).write(key);
            leaf.values_pointer().add(index).write(value);
            (*leaf.header_pointer()).length = (length + 1) as u16;
        }
    }

    /// Removes and returns `(K, V)` at `index`, shifting `index + 1..length` left by 1.
    ///
    /// # Safety
    /// `leaf` must be exclusively accessible with `index < length`.
    pub(crate) unsafe fn remove_at<K, V>(leaf: LeafPointer<K, V>, index: usize) -> (K, V) {
        // SAFETY: Caller guarantees exclusive access and `index < length`.
        unsafe {
            let length = Self::length(leaf);
            debug_assert!(index < length);
            let key = leaf.keys_pointer().add(index).read();
            let value = leaf.values_pointer().add(index).read();
            Self::shift_entries(leaf, index + 1, index, length - index - 1);
            (*leaf.header_pointer()).length = (length - 1) as u16;
            (key, value)
        }
    }

    /// Splits a full `LeafNode` while inserting `(key, value)` at `index`.
    /// Returns `(separator_key, new_right_leaf)` and splices `right` after `leaf`.
    ///
    /// Panic-safe: `K::clone` and allocation happen before any raw memory moves.
    ///
    /// # Safety
    /// `leaf` must be exclusively accessible and full (`length == LeafLayout::CAPACITY`).
    pub(crate) unsafe fn split_and_insert<K: Clone, V>(
        leaf: LeafPointer<K, V>,
        index: usize,
        key: K,
        value: V,
    ) -> (K, LeafPointer<K, V>) {
        let capacity = LeafLayout::<K, V>::CAPACITY;
        let split_at = capacity / 2;
        let right_length = (capacity + 1) - split_at;

        // SAFETY: Caller guarantees exclusive access to full `leaf`.
        unsafe {
            debug_assert_eq!(Self::length(leaf), capacity);
            debug_assert!(index <= capacity);

            // Clone separator FIRST so any panic leaves `leaf` untouched.
            let separator = if index == split_at {
                key.clone()
            } else if index < split_at {
                Self::key_at(leaf, split_at - 1).clone()
            } else {
                Self::key_at(leaf, split_at).clone()
            };

            let right = Self::allocate::<K, V>();

            if index < split_at {
                let move_start = split_at - 1;
                debug_assert_eq!(capacity - move_start, right_length);
                Self::copy_entries_nonoverlapping(leaf, move_start, right, 0, right_length);
                Self::shift_entries(leaf, index, index + 1, move_start - index);
                leaf.keys_pointer().add(index).write(key);
                leaf.values_pointer().add(index).write(value);
            } else {
                let right_index = index - split_at;
                let right_after = capacity - index;
                debug_assert_eq!(right_index + 1 + right_after, right_length);
                Self::copy_entries_nonoverlapping(leaf, split_at, right, 0, right_index);
                right.keys_pointer().add(right_index).write(key);
                right.values_pointer().add(right_index).write(value);
                Self::copy_entries_nonoverlapping(leaf, index, right, right_index + 1, right_after);
            }

            (*leaf.header_pointer()).length = split_at as u16;
            (*right.header_pointer()).length = right_length as u16;

            // Splice `right` into the doubly-linked leaf chain right after `leaf`.
            let old_next = (*leaf.header_pointer()).next;
            (*right.header_pointer()).previous = Some(leaf);
            (*right.header_pointer()).next = old_next;
            (*leaf.header_pointer()).next = Some(right);
            if let Some(next_leaf) = old_next {
                (*next_leaf.header_pointer()).previous = Some(right);
            }

            (separator, right)
        }
    }

    /// Appends all entries from `right` onto `left`, empties `right`,
    /// and unlinks `right` from the doubly-linked leaf chain.
    ///
    /// # Safety
    /// `left` and `right` must be distinct, exclusively accessible adjacent leaves
    /// with `left.length + right.length <= LeafLayout::CAPACITY`.
    pub(crate) unsafe fn merge_from_right<K, V>(left: LeafPointer<K, V>, right: LeafPointer<K, V>) {
        debug_assert_ne!(left, right);
        // SAFETY: Distinct, exclusively accessible leaves.
        unsafe {
            let left_length = Self::length(left);
            let right_length = Self::length(right);
            debug_assert!(left_length + right_length <= LeafLayout::<K, V>::CAPACITY);

            if right_length > 0 {
                Self::copy_entries_nonoverlapping(right, 0, left, left_length, right_length);
                (*left.header_pointer()).length = (left_length + right_length) as u16;
                (*right.header_pointer()).length = 0;
            }

            let after = (*right.header_pointer()).next;
            (*left.header_pointer()).next = after;
            if let Some(after_leaf) = after {
                (*after_leaf.header_pointer()).previous = Some(left);
            }
            (*right.header_pointer()).previous = None;
            (*right.header_pointer()).next = None;
        }
    }

    /// Borrows the last entry from `left` into the front of `right`.
    /// Returns the new separator key for the parent `BranchNode`.
    ///
    /// # Safety
    /// `left` and `right` must be distinct, exclusively accessible leaves with
    /// `left.length > leaf_minimum` and `right.length < leaf_capacity`.
    pub(crate) unsafe fn borrow_from_left<K: Clone, V>(
        left: LeafPointer<K, V>,
        right: LeafPointer<K, V>,
    ) -> K {
        debug_assert_ne!(left, right);
        // SAFETY: Distinct, exclusively accessible leaves.
        unsafe {
            let left_length = Self::length(left);
            debug_assert!(left_length > leaf_minimum::<K, V>());
            debug_assert!(Self::length(right) < LeafLayout::<K, V>::CAPACITY);

            let new_separator = Self::key_at(left, left_length - 1).clone();
            let (key, value) = Self::remove_at(left, left_length - 1);
            Self::insert_at(right, 0, key, value);
            new_separator
        }
    }

    /// Borrows the first entry from `right` into the back of `left`.
    /// Returns the new separator key for the parent `BranchNode` (the new `right[0]`).
    ///
    /// # Safety
    /// `left` and `right` must be distinct, exclusively accessible leaves with
    /// `right.length > leaf_minimum` and `left.length < leaf_capacity`.
    pub(crate) unsafe fn borrow_from_right<K: Clone, V>(
        left: LeafPointer<K, V>,
        right: LeafPointer<K, V>,
    ) -> K {
        debug_assert_ne!(left, right);
        // SAFETY: Distinct, exclusively accessible leaves.
        unsafe {
            debug_assert!(Self::length(right) > leaf_minimum::<K, V>());
            debug_assert!(Self::length(left) < LeafLayout::<K, V>::CAPACITY);

            let new_separator = Self::key_at(right, 1).clone();
            let (key, value) = Self::remove_at(right, 0);
            let left_length = Self::length(left);
            Self::insert_at(left, left_length, key, value);
            new_separator
        }
    }

    /// Splits `leaf` at `split_index`, moving entries `split_index..length` into a newly
    /// allocated right leaf (with detached `previous`/`next` links) and returning it.
    ///
    /// # Safety
    /// `leaf` must be exclusively accessible with `0 < split_index < length`.
    pub(crate) unsafe fn split_at<K, V>(
        leaf: LeafPointer<K, V>,
        split_index: usize,
    ) -> LeafPointer<K, V> {
        // SAFETY: Caller guarantees exclusive access and valid `split_index`.
        unsafe {
            let length = Self::length(leaf);
            debug_assert!(split_index > 0 && split_index < length);
            let right_leaf = Self::allocate::<K, V>();
            let right_length = length - split_index;
            Self::copy_entries_nonoverlapping(leaf, split_index, right_leaf, 0, right_length);
            (*leaf.header_pointer()).length = split_index as u16;
            (*right_leaf.header_pointer()).length = right_length as u16;
            right_leaf
        }
    }

    /// Returns a reference to the key that will become `right[0]` after [`Self::rebalance_pair`].
    ///
    /// Allows cloning the post-rebalance separator *before* mutating either leaf (panic safety).
    ///
    /// # Safety
    /// `left` and `right` must be valid leaves with `left.length + right.length > leaf_capacity`.
    #[inline]
    pub(crate) unsafe fn rebalance_separator_key<'a, K, V>(
        left: LeafPointer<K, V>,
        right: LeafPointer<K, V>,
    ) -> &'a K {
        // SAFETY: Caller guarantees valid leaves with `left_length + right_length > leaf_capacity >= 4`.
        unsafe {
            let left_length = Self::length(left);
            let right_length = Self::length(right);
            let target_left = (left_length + right_length) / 2;
            if left_length < target_left {
                Self::key_at(right, target_left - left_length)
            } else if left_length > target_left {
                Self::key_at(left, target_left)
            } else {
                Self::key_at(right, 0)
            }
        }
    }

    /// Evenly rebalances two adjacent leaves whose combined length exceeds `leaf_capacity`,
    /// ensuring both leaves end with `>= leaf_minimum` and `<= leaf_capacity` entries.
    ///
    /// # Safety
    /// `left` and `right` must be distinct, exclusively accessible leaves with
    /// `left.length + right.length > leaf_capacity`.
    pub(crate) unsafe fn rebalance_pair<K, V>(left: LeafPointer<K, V>, right: LeafPointer<K, V>) {
        debug_assert_ne!(left, right);
        // SAFETY: Caller guarantees exclusive access to both distinct leaves.
        unsafe {
            let left_length = Self::length(left);
            let right_length = Self::length(right);
            let total = left_length + right_length;
            debug_assert!(total > leaf_capacity::<K, V>());
            let target_left = total / 2;
            let target_right = total - target_left;

            if left_length < target_left {
                let move_count = target_left - left_length;
                Self::copy_entries_nonoverlapping(right, 0, left, left_length, move_count);
                Self::shift_entries(right, move_count, 0, target_right);
            } else if left_length > target_left {
                let move_count = left_length - target_left;
                Self::shift_entries(right, 0, move_count, right_length);
                Self::copy_entries_nonoverlapping(left, target_left, right, 0, move_count);
            }

            (*left.header_pointer()).length = target_left as u16;
            (*right.header_pointer()).length = target_right as u16;
        }
    }
}
