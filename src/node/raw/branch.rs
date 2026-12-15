//! Low-level `unsafe` operations on `BranchNode` heap blocks (`[BranchHeader | keys | children]`).

use alloc::alloc::{alloc, handle_alloc_error};
use core::ptr::{self, NonNull};
use core::slice;

use super::{
    BlockDeallocGuard, BranchHeader, BranchPtr, BranchSpec, ErasedPtr, LeafPtr, NodePtr,
    branch_min,
};

/// Namespace of low-level operations on `BranchPtr<K, V>` blocks.
pub(crate) struct BranchNode;

impl BranchNode {
    /// Allocates a new `BranchNode` block at `height` (must be `>= 1`) with 0 keys.
    #[inline]
    pub(crate) fn alloc<K, V>(height: u16) -> BranchPtr<K, V> {
        debug_assert!(height >= 1);
        let layout = BranchSpec::<K, V>::LAYOUT;
        // SAFETY: `BranchHeader` has non-zero size, so `layout.size() > 0`.
        let raw = unsafe { alloc(layout) };
        let Some(nn) = NonNull::new(raw) else {
            handle_alloc_error(layout);
        };
        let ptr = BranchPtr::from_erased(nn);
        // SAFETY: `ptr` was just allocated with `BranchSpec::LAYOUT`.
        unsafe {
            ptr.hdr_ptr().write(BranchHeader {
                len: 0,
                height,
                parent: None,
            });
        }
        ptr
    }

    /// Drops the initialized separator keys of `ptr` (NOT its children) and frees the block.
    ///
    /// # Safety
    /// `ptr` must have been allocated by `BranchNode::alloc` and must be uniquely owned.
    #[inline]
    pub(crate) unsafe fn dealloc<K, V>(ptr: BranchPtr<K, V>) {
        let _block_guard = BlockDeallocGuard(ptr.base(), BranchSpec::<K, V>::LAYOUT);
        // SAFETY: `ptr` is uniquely owned.
        unsafe {
            let len = (*ptr.hdr_ptr()).len as usize;
            (*ptr.hdr_ptr()).len = 0;
            if len > 0 {
                let keys_ptr = ptr::slice_from_raw_parts_mut(ptr.keys_ptr(), len);
                ptr::drop_in_place(keys_ptr);
            }
        }
    }

    /// Creates a new root `BranchNode` with two children and a single separator key.
    ///
    /// # Safety
    /// `left` and `right` must be valid, exclusively accessible nodes at height `height - 1`.
    pub(crate) unsafe fn new_root<K, V>(
        height: u16,
        left: NodePtr<K, V>,
        sep: K,
        right: NodePtr<K, V>,
    ) -> BranchPtr<K, V> {
        let ptr = Self::alloc::<K, V>(height);
        // SAFETY: `ptr` was just allocated and is uniquely owned.
        unsafe {
            ptr.keys_ptr().write(sep);
            ptr.children_ptr().write(left.to_erased());
            ptr.children_ptr().add(1).write(right.to_erased());
            (*ptr.hdr_ptr()).len = 1;
            left.set_parent(Some(ptr));
            right.set_parent(Some(ptr));
        }
        ptr
    }

    #[inline]
    pub(crate) unsafe fn len<K, V>(ptr: BranchPtr<K, V>) -> usize {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).len as usize }
    }

    #[inline]
    pub(crate) unsafe fn height<K, V>(ptr: BranchPtr<K, V>) -> usize {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).height as usize }
    }

    #[inline]
    pub(crate) unsafe fn parent<K, V>(ptr: BranchPtr<K, V>) -> Option<BranchPtr<K, V>> {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).parent }
    }

    #[inline]
    pub(crate) unsafe fn is_full<K, V>(ptr: BranchPtr<K, V>) -> bool {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { Self::len(ptr) == BranchSpec::<K, V>::CAP }
    }

    #[inline]
    pub(crate) unsafe fn keys<'a, K, V>(ptr: BranchPtr<K, V>) -> &'a [K] {
        // SAFETY: Caller guarantees `ptr` is valid for `'a`.
        unsafe {
            let len = Self::len(ptr);
            slice::from_raw_parts(ptr.keys_ptr(), len)
        }
    }

    #[inline]
    pub(crate) unsafe fn replace_key<K, V>(ptr: BranchPtr<K, V>, idx: usize, key: K) -> K {
        // SAFETY: Caller guarantees exclusive access and `idx < len`.
        unsafe {
            debug_assert!(idx < Self::len(ptr));
            core::mem::replace(&mut *ptr.keys_ptr().add(idx), key)
        }
    }

    #[inline]
    pub(crate) unsafe fn child_at<K, V>(ptr: BranchPtr<K, V>, idx: usize) -> NodePtr<K, V> {
        // SAFETY: Caller guarantees `ptr` is valid and `idx <= len`.
        unsafe {
            debug_assert!(idx <= Self::len(ptr));
            let raw = *ptr.children_ptr().add(idx);
            if (*ptr.hdr_ptr()).height == 1 {
                NodePtr::Leaf(LeafPtr::from_erased(raw))
            } else {
                NodePtr::Branch(BranchPtr::from_erased(raw))
            }
        }
    }

    /// Finds the slot index of `child` inside `children[..=len]`.
    #[inline]
    pub(crate) unsafe fn index_of_child<K, V>(ptr: BranchPtr<K, V>, child: ErasedPtr) -> usize {
        // SAFETY: Caller guarantees `ptr` is valid and `children[..=len]` are initialized.
        unsafe {
            let count = Self::len(ptr) + 1;
            let slice = slice::from_raw_parts(ptr.children_ptr(), count);
            slice
                .iter()
                .position(|&p| p == child)
                .expect("child pointer not found in parent BranchNode")
        }
    }

    /// Sets `parent = Some(self_ptr)` on children in `start..end`.
    ///
    /// # Safety
    /// `self_ptr` and its children in `start..end` must be exclusively accessible.
    pub(crate) unsafe fn sync_children_parents<K, V>(
        self_ptr: BranchPtr<K, V>,
        start: usize,
        end: usize,
    ) {
        // SAFETY: Caller guarantees exclusive access.
        unsafe {
            debug_assert!(end <= Self::len(self_ptr) + 1);
            for i in start..end {
                Self::child_at(self_ptr, i).set_parent(Some(self_ptr));
            }
        }
    }

    /// Inserts `(sep, right_child)` at key index `idx` (`right_child` at `children[idx + 1]`).
    ///
    /// # Safety
    /// `self_ptr` must be non-full and exclusively accessible along with `right_child`.
    pub(crate) unsafe fn insert_at<K, V>(
        self_ptr: BranchPtr<K, V>,
        idx: usize,
        sep: K,
        right_child: NodePtr<K, V>,
    ) {
        // SAFETY: Caller guarantees exclusive access.
        unsafe {
            let len = Self::len(self_ptr);
            debug_assert!(len < BranchSpec::<K, V>::CAP);
            debug_assert!(idx <= len);

            let k_base = self_ptr.keys_ptr();
            let c_base = self_ptr.children_ptr();
            let key_tail = len - idx;
            if key_tail > 0 {
                ptr::copy(k_base.add(idx), k_base.add(idx + 1), key_tail);
                ptr::copy(c_base.add(idx + 1), c_base.add(idx + 2), key_tail);
            }
            k_base.add(idx).write(sep);
            c_base.add(idx + 1).write(right_child.to_erased());
            (*self_ptr.hdr_ptr()).len = (len + 1) as u16;

            right_child.set_parent(Some(self_ptr));
        }
    }

    /// Splits a full `BranchNode` while inserting `(sep, right_child)` at key index `idx`.
    /// Returns `(promoted_key, new_right_branch_ptr)` without cloning any keys.
    ///
    /// # Safety
    /// `self_ptr` must be full and exclusively accessible along with its children and `right_child`.
    pub(crate) unsafe fn split_and_insert<K, V>(
        self_ptr: BranchPtr<K, V>,
        idx: usize,
        sep: K,
        right_child: NodePtr<K, V>,
    ) -> (K, BranchPtr<K, V>) {
        let cap = BranchSpec::<K, V>::CAP;
        let mid = cap / 2;
        let right_len = cap - mid;

        // SAFETY: Caller guarantees exclusive access.
        unsafe {
            debug_assert_eq!(Self::len(self_ptr), cap);
            debug_assert!(idx <= cap);

            let height = (*self_ptr.hdr_ptr()).height;
            let right_ptr = Self::alloc::<K, V>(height);

            let lk = self_ptr.keys_ptr();
            let lc = self_ptr.children_ptr();
            let rk = right_ptr.keys_ptr();
            let rc = right_ptr.children_ptr();

            let promoted: K;

            if idx < mid {
                promoted = lk.add(mid - 1).read();
                ptr::copy_nonoverlapping(lk.add(mid), rk, right_len);
                ptr::copy_nonoverlapping(lc.add(mid), rc, right_len + 1);

                let shift = (mid - 1) - idx;
                if shift > 0 {
                    ptr::copy(lk.add(idx), lk.add(idx + 1), shift);
                    ptr::copy(lc.add(idx + 1), lc.add(idx + 2), shift);
                }
                lk.add(idx).write(sep);
                lc.add(idx + 1).write(right_child.to_erased());
            } else if idx == mid {
                promoted = sep;
                ptr::copy_nonoverlapping(lk.add(mid), rk, right_len);
                rc.write(right_child.to_erased());
                ptr::copy_nonoverlapping(lc.add(mid + 1), rc.add(1), right_len);
            } else {
                promoted = lk.add(mid).read();
                let r_idx = idx - (mid + 1);
                let r_after = cap - idx;
                debug_assert_eq!(r_idx + 1 + r_after, right_len);

                if r_idx > 0 {
                    ptr::copy_nonoverlapping(lk.add(mid + 1), rk, r_idx);
                }
                rk.add(r_idx).write(sep);
                if r_after > 0 {
                    ptr::copy_nonoverlapping(lk.add(idx), rk.add(r_idx + 1), r_after);
                }

                ptr::copy_nonoverlapping(lc.add(mid + 1), rc, r_idx + 1);
                rc.add(r_idx + 1).write(right_child.to_erased());
                if r_after > 0 {
                    ptr::copy_nonoverlapping(lc.add(idx + 1), rc.add(r_idx + 2), r_after);
                }
            }

            (*self_ptr.hdr_ptr()).len = mid as u16;
            (*right_ptr.hdr_ptr()).len = right_len as u16;

            if idx < mid {
                right_child.set_parent(Some(self_ptr));
            }
            Self::sync_children_parents(right_ptr, 0, right_len + 1);

            (promoted, right_ptr)
        }
    }

    /// Removes separator key at `key_idx` and child at `key_idx + 1`.
    ///
    /// # Safety
    /// `self_ptr` must be exclusively accessible with `key_idx < len`.
    pub(crate) unsafe fn remove_key_and_right_child<K, V>(
        self_ptr: BranchPtr<K, V>,
        key_idx: usize,
    ) -> (K, NodePtr<K, V>) {
        // SAFETY: Caller guarantees exclusive access.
        unsafe {
            let len = Self::len(self_ptr);
            debug_assert!(key_idx < len);

            let k_base = self_ptr.keys_ptr();
            let c_base = self_ptr.children_ptr();
            let removed_key = k_base.add(key_idx).read();
            let removed_child = Self::child_at(self_ptr, key_idx + 1);

            let tail = len - key_idx - 1;
            if tail > 0 {
                ptr::copy(k_base.add(key_idx + 1), k_base.add(key_idx), tail);
                ptr::copy(c_base.add(key_idx + 2), c_base.add(key_idx + 1), tail);
            }
            (*self_ptr.hdr_ptr()).len = (len - 1) as u16;

            (removed_key, removed_child)
        }
    }

    /// Rotates one key/child from `children[key_idx]` through `keys[key_idx]` into `children[key_idx + 1]`.
    ///
    /// # Safety
    /// `parent_ptr` must have `BranchNode` children, `key_idx < parent.len()`, and exclusive access.
    pub(crate) unsafe fn rotate_from_left<K, V>(parent_ptr: BranchPtr<K, V>, key_idx: usize) {
        // SAFETY: Caller guarantees exclusive access and branch children.
        unsafe {
            let left_ptr = Self::child_at(parent_ptr, key_idx).unwrap_branch();
            let right_ptr = Self::child_at(parent_ptr, key_idx + 1).unwrap_branch();
            let parent_sep = parent_ptr.keys_ptr().add(key_idx).read();

            let l_len = Self::len(left_ptr);
            let r_len = Self::len(right_ptr);
            debug_assert!(l_len > branch_min::<K>());
            debug_assert!(r_len < BranchSpec::<K, V>::CAP);

            let promoted = left_ptr.keys_ptr().add(l_len - 1).read();
            let moved_child = *left_ptr.children_ptr().add(l_len);
            (*left_ptr.hdr_ptr()).len = (l_len - 1) as u16;

            let rk = right_ptr.keys_ptr();
            let rc = right_ptr.children_ptr();
            if r_len > 0 {
                ptr::copy(rk, rk.add(1), r_len);
            }
            ptr::copy(rc, rc.add(1), r_len + 1);
            rk.write(parent_sep);
            rc.write(moved_child);
            (*right_ptr.hdr_ptr()).len = (r_len + 1) as u16;

            Self::child_at(right_ptr, 0).set_parent(Some(right_ptr));
            parent_ptr.keys_ptr().add(key_idx).write(promoted);
        }
    }

    /// Rotates one key/child from `children[key_idx + 1]` through `keys[key_idx]` into `children[key_idx]`.
    ///
    /// # Safety
    /// `parent_ptr` must have `BranchNode` children, `key_idx < parent.len()`, and exclusive access.
    pub(crate) unsafe fn rotate_from_right<K, V>(parent_ptr: BranchPtr<K, V>, key_idx: usize) {
        // SAFETY: Caller guarantees exclusive access and branch children.
        unsafe {
            let left_ptr = Self::child_at(parent_ptr, key_idx).unwrap_branch();
            let right_ptr = Self::child_at(parent_ptr, key_idx + 1).unwrap_branch();
            let parent_sep = parent_ptr.keys_ptr().add(key_idx).read();

            let l_len = Self::len(left_ptr);
            let r_len = Self::len(right_ptr);
            debug_assert!(r_len > branch_min::<K>());
            debug_assert!(l_len < BranchSpec::<K, V>::CAP);

            let rk = right_ptr.keys_ptr();
            let rc = right_ptr.children_ptr();
            let promoted = rk.read();
            let moved_child = *rc;

            let new_r_len = r_len - 1;
            if new_r_len > 0 {
                ptr::copy(rk.add(1), rk, new_r_len);
            }
            ptr::copy(rc.add(1), rc, new_r_len + 1);
            (*right_ptr.hdr_ptr()).len = new_r_len as u16;

            left_ptr.keys_ptr().add(l_len).write(parent_sep);
            left_ptr.children_ptr().add(l_len + 1).write(moved_child);
            (*left_ptr.hdr_ptr()).len = (l_len + 1) as u16;

            Self::child_at(left_ptr, l_len + 1).set_parent(Some(left_ptr));
            parent_ptr.keys_ptr().add(key_idx).write(promoted);
        }
    }

    /// Merges `parent_sep` and all keys/children from `right_ptr` into the back of `left_ptr`.
    ///
    /// # Safety
    /// `left_ptr` and `right_ptr` must be distinct, exclusively accessible branches of the same
    /// height with `left.len + 1 + right.len <= BranchSpec::CAP`.
    pub(crate) unsafe fn merge_from_right<K, V>(
        left_ptr: BranchPtr<K, V>,
        right_ptr: BranchPtr<K, V>,
        parent_sep: K,
    ) {
        debug_assert_ne!(left_ptr, right_ptr);
        // SAFETY: Distinct, exclusively accessible branches.
        unsafe {
            let l_len = Self::len(left_ptr);
            let r_len = Self::len(right_ptr);
            debug_assert!(l_len + 1 + r_len <= BranchSpec::<K, V>::CAP);

            left_ptr.keys_ptr().add(l_len).write(parent_sep);
            if r_len > 0 {
                ptr::copy_nonoverlapping(
                    right_ptr.keys_ptr(),
                    left_ptr.keys_ptr().add(l_len + 1),
                    r_len,
                );
            }
            ptr::copy_nonoverlapping(
                right_ptr.children_ptr(),
                left_ptr.children_ptr().add(l_len + 1),
                r_len + 1,
            );

            let new_len = l_len + 1 + r_len;
            (*left_ptr.hdr_ptr()).len = new_len as u16;
            (*right_ptr.hdr_ptr()).len = 0;

            Self::sync_children_parents(left_ptr, l_len + 1, new_len + 1);
        }
    }
}
