//! Low-level `unsafe` operations on `BranchNode` heap blocks (`[BranchHeader | keys | children]`).

use alloc::alloc::{alloc, handle_alloc_error};
use core::borrow::Borrow;
use core::cmp::Ordering;
use core::ptr::{self, NonNull};
use core::slice;

use super::{
    BlockDeallocateGuard, BranchHeader, BranchLayout, BranchPointer, ErasedPointer, LeafPointer,
    NodePointer, branch_capacity, branch_minimum,
};

/// Result of dissolving a `BranchNode` around a split child during `split_off`.
pub(crate) struct DissolvedBranch<K, V> {
    pub(crate) left_subtree: Option<(NodePointer<K, V>, usize)>,
    pub(crate) left_separator: Option<K>,
    pub(crate) right_separator: Option<K>,
    pub(crate) right_subtree: Option<(NodePointer<K, V>, usize)>,
}

/// Namespace of low-level operations on `BranchPointer<K, V>` blocks.
pub(crate) struct BranchNode;

impl BranchNode {
    /// Allocates a new `BranchNode` block at `height` (must be `>= 1`) with 0 keys.
    #[inline]
    pub(crate) fn allocate<K, V>(height: u16) -> BranchPointer<K, V> {
        debug_assert!(height >= 1);
        let layout = BranchLayout::<K, V>::LAYOUT;
        // SAFETY: `BranchHeader` has non-zero size, so `layout.size() > 0`.
        let raw = unsafe { alloc(layout) };
        let Some(non_null) = NonNull::new(raw) else {
            handle_alloc_error(layout);
        };
        let branch = BranchPointer::from_erased(non_null);
        // SAFETY: `branch` was just allocated with `BranchLayout::LAYOUT`.
        unsafe {
            branch.header_pointer().write(BranchHeader { length: 0, height });
        }
        branch
    }

    /// Drops the initialized separator keys of `branch` (NOT its children) and frees the block.
    ///
    /// # Safety
    /// `branch` must have been allocated by `BranchNode::allocate` and must be uniquely owned.
    #[inline]
    pub(crate) unsafe fn deallocate<K, V>(branch: BranchPointer<K, V>) {
        let _block_guard = BlockDeallocateGuard(branch.base(), BranchLayout::<K, V>::LAYOUT);
        // SAFETY: `branch` is uniquely owned.
        unsafe {
            let length = (*branch.header_pointer()).length as usize;
            (*branch.header_pointer()).length = 0;
            if length > 0 {
                let keys_slice = ptr::slice_from_raw_parts_mut(branch.keys_pointer(), length);
                ptr::drop_in_place(keys_slice);
            }
        }
    }

    /// Creates a new root `BranchNode` with two children and a single separator key.
    ///
    /// # Safety
    /// `left` and `right` must be valid, exclusively accessible nodes at height `height - 1`.
    pub(crate) unsafe fn new_root<K, V>(
        height: u16,
        left: NodePointer<K, V>,
        separator: K,
        right: NodePointer<K, V>,
    ) -> BranchPointer<K, V> {
        let branch = Self::allocate::<K, V>(height);
        // SAFETY: `branch` was just allocated and is uniquely owned.
        unsafe {
            branch.keys_pointer().write(separator);
            branch.children_pointer().write(left.to_erased());
            branch.children_pointer().add(1).write(right.to_erased());
            (*branch.header_pointer()).length = 1;
        }
        branch
    }

    #[inline]
    pub(crate) unsafe fn length<K, V>(branch: BranchPointer<K, V>) -> usize {
        // SAFETY: Caller guarantees `branch` is valid.
        unsafe { (*branch.header_pointer()).length as usize }
    }

    #[inline]
    pub(crate) unsafe fn height<K, V>(branch: BranchPointer<K, V>) -> usize {
        // SAFETY: Caller guarantees `branch` is valid.
        unsafe { (*branch.header_pointer()).height as usize }
    }

    #[inline]
    pub(crate) unsafe fn is_full<K, V>(branch: BranchPointer<K, V>) -> bool {
        // SAFETY: Caller guarantees `branch` is valid.
        unsafe { Self::length(branch) == BranchLayout::<K, V>::CAPACITY }
    }

    #[inline]
    pub(crate) unsafe fn keys<'a, K, V>(branch: BranchPointer<K, V>) -> &'a [K] {
        // SAFETY: Caller guarantees `branch` is valid for `'a`.
        unsafe {
            let length = Self::length(branch);
            slice::from_raw_parts(branch.keys_pointer(), length)
        }
    }

    /// Returns the child index in `branch` whose subtree may contain the target key,
    /// using a custom comparator (`key.cmp(target)`).
    ///
    /// Recall the fence invariant: `children[index]` holds keys `< keys[index]`, while
    /// `children[index + 1]` holds keys `>= keys[index]`.
    #[inline]
    pub(crate) unsafe fn child_index_by<K, V>(
        branch: BranchPointer<K, V>,
        mut compare: impl FnMut(&K) -> Ordering,
    ) -> usize {
        // SAFETY: Caller guarantees `branch` is valid for shared reads.
        let keys = unsafe { Self::keys(branch) };
        keys.partition_point(|key| compare(key) != Ordering::Greater)
    }

    /// Returns the child index in `branch` whose subtree may contain `target`.
    #[inline]
    pub(crate) unsafe fn child_index_for<K, Q, V>(branch: BranchPointer<K, V>, target: &Q) -> usize
    where
        K: Borrow<Q> + Ord,
        Q: Ord + ?Sized,
    {
        // SAFETY: Caller guarantees `branch` is valid for shared reads.
        unsafe { Self::child_index_by(branch, |key| key.borrow().cmp(target)) }
    }

    #[inline]
    pub(crate) unsafe fn replace_key<K, V>(branch: BranchPointer<K, V>, index: usize, key: K) -> K {
        // SAFETY: Caller guarantees exclusive access and `index < length`.
        unsafe {
            debug_assert!(index < Self::length(branch));
            core::mem::replace(&mut *branch.keys_pointer().add(index), key)
        }
    }

    #[inline]
    pub(crate) unsafe fn child_at<K, V>(branch: BranchPointer<K, V>, index: usize) -> NodePointer<K, V> {
        // SAFETY: Caller guarantees `branch` is valid and `index <= length`.
        unsafe {
            debug_assert!(index <= Self::length(branch));
            let raw = *branch.children_pointer().add(index);
            if (*branch.header_pointer()).height == 1 {
                NodePointer::Leaf(LeafPointer::from_erased(raw))
            } else {
                NodePointer::Branch(BranchPointer::from_erased(raw))
            }
        }
    }

    /// Reads the raw child pointer at `index` without loading `BranchHeader::height`.
    ///
    /// # Safety
    /// `branch` must be valid and `index <= length`.
    #[inline]
    pub(crate) unsafe fn erased_child_at<K, V>(
        branch: BranchPointer<K, V>,
        index: usize,
    ) -> ErasedPointer {
        // SAFETY: Caller guarantees `branch` is valid and `index <= length`.
        unsafe {
            debug_assert!(index <= Self::length(branch));
            *branch.children_pointer().add(index)
        }
    }

    /// Overwrites the child pointer at `index` without modifying any separator key.
    ///
    /// # Safety
    /// `branch` and `child` must be exclusively accessible with `index <= length`.
    #[inline]
    pub(crate) unsafe fn set_child<K, V>(
        branch: BranchPointer<K, V>,
        index: usize,
        child: NodePointer<K, V>,
    ) {
        // SAFETY: Caller guarantees exclusive access and `index <= length`.
        unsafe {
            debug_assert!(index <= Self::length(branch));
            branch.children_pointer().add(index).write(child.to_erased());
        }
    }

    /// Appends `(separator, right_child)` to the end of a non-full `branch` without shifting.
    ///
    /// # Safety
    /// `branch` must be non-full and exclusively accessible along with `right_child`.
    #[inline]
    pub(crate) unsafe fn push_back<K, V>(
        branch: BranchPointer<K, V>,
        separator: K,
        right_child: NodePointer<K, V>,
    ) {
        // SAFETY: Caller guarantees exclusive access and room in `branch`.
        unsafe {
            let length = Self::length(branch);
            debug_assert!(length < BranchLayout::<K, V>::CAPACITY);
            branch.keys_pointer().add(length).write(separator);
            branch
                .children_pointer()
                .add(length + 1)
                .write(right_child.to_erased());
            (*branch.header_pointer()).length = (length + 1) as u16;
        }
    }

    /// Inserts `(separator, right_child)` at key index `index` (`right_child` at `children[index + 1]`).
    ///
    /// # Safety
    /// `branch` must be non-full and exclusively accessible along with `right_child`.
    pub(crate) unsafe fn insert_at<K, V>(
        branch: BranchPointer<K, V>,
        index: usize,
        separator: K,
        right_child: NodePointer<K, V>,
    ) {
        // SAFETY: Caller guarantees exclusive access.
        unsafe {
            let length = Self::length(branch);
            debug_assert!(length < BranchLayout::<K, V>::CAPACITY);
            debug_assert!(index <= length);

            let keys = branch.keys_pointer();
            let children = branch.children_pointer();
            let tail = length - index;
            if tail > 0 {
                ptr::copy(keys.add(index), keys.add(index + 1), tail);
                ptr::copy(children.add(index + 1), children.add(index + 2), tail);
            }
            keys.add(index).write(separator);
            children.add(index + 1).write(right_child.to_erased());
            (*branch.header_pointer()).length = (length + 1) as u16;
        }
    }

    /// Splits a full `BranchNode` while inserting `(separator, right_child)` at key index `index`.
    /// Returns `(promoted_key, new_right_branch)` without cloning any keys.
    ///
    /// # Safety
    /// `branch` must be full and exclusively accessible along with its children and `right_child`.
    pub(crate) unsafe fn split_and_insert<K, V>(
        branch: BranchPointer<K, V>,
        index: usize,
        separator: K,
        right_child: NodePointer<K, V>,
    ) -> (K, BranchPointer<K, V>) {
        let capacity = BranchLayout::<K, V>::CAPACITY;
        let middle = capacity / 2;
        let right_length = capacity - middle;

        // SAFETY: Caller guarantees exclusive access.
        unsafe {
            debug_assert_eq!(Self::length(branch), capacity);
            debug_assert!(index <= capacity);

            let height = (*branch.header_pointer()).height;
            let right = Self::allocate::<K, V>(height);

            let left_keys = branch.keys_pointer();
            let left_children = branch.children_pointer();
            let right_keys = right.keys_pointer();
            let right_children = right.children_pointer();

            let promoted: K;

            if index < middle {
                promoted = left_keys.add(middle - 1).read();
                ptr::copy_nonoverlapping(left_keys.add(middle), right_keys, right_length);
                ptr::copy_nonoverlapping(
                    left_children.add(middle),
                    right_children,
                    right_length + 1,
                );

                let shift = (middle - 1) - index;
                if shift > 0 {
                    ptr::copy(left_keys.add(index), left_keys.add(index + 1), shift);
                    ptr::copy(
                        left_children.add(index + 1),
                        left_children.add(index + 2),
                        shift,
                    );
                }
                left_keys.add(index).write(separator);
                left_children.add(index + 1).write(right_child.to_erased());
            } else if index == middle {
                promoted = separator;
                ptr::copy_nonoverlapping(left_keys.add(middle), right_keys, right_length);
                right_children.write(right_child.to_erased());
                ptr::copy_nonoverlapping(
                    left_children.add(middle + 1),
                    right_children.add(1),
                    right_length,
                );
            } else {
                promoted = left_keys.add(middle).read();
                let right_index = index - (middle + 1);
                let right_after = capacity - index;
                debug_assert_eq!(right_index + 1 + right_after, right_length);

                if right_index > 0 {
                    ptr::copy_nonoverlapping(left_keys.add(middle + 1), right_keys, right_index);
                }
                right_keys.add(right_index).write(separator);
                if right_after > 0 {
                    ptr::copy_nonoverlapping(
                        left_keys.add(index),
                        right_keys.add(right_index + 1),
                        right_after,
                    );
                }

                ptr::copy_nonoverlapping(
                    left_children.add(middle + 1),
                    right_children,
                    right_index + 1,
                );
                right_children
                    .add(right_index + 1)
                    .write(right_child.to_erased());
                if right_after > 0 {
                    ptr::copy_nonoverlapping(
                        left_children.add(index + 1),
                        right_children.add(right_index + 2),
                        right_after,
                    );
                }
            }

            (*branch.header_pointer()).length = middle as u16;
            (*right.header_pointer()).length = right_length as u16;

            (promoted, right)
        }
    }

    /// Removes separator key at `key_index` and child at `key_index + 1`.
    ///
    /// # Safety
    /// `branch` must be exclusively accessible with `key_index < length`.
    pub(crate) unsafe fn remove_key_and_right_child<K, V>(
        branch: BranchPointer<K, V>,
        key_index: usize,
    ) -> (K, NodePointer<K, V>) {
        // SAFETY: Caller guarantees exclusive access.
        unsafe {
            let length = Self::length(branch);
            debug_assert!(key_index < length);

            let keys = branch.keys_pointer();
            let children = branch.children_pointer();
            let removed_key = keys.add(key_index).read();
            let removed_child = Self::child_at(branch, key_index + 1);

            let tail = length - key_index - 1;
            if tail > 0 {
                ptr::copy(keys.add(key_index + 1), keys.add(key_index), tail);
                ptr::copy(children.add(key_index + 2), children.add(key_index + 1), tail);
            }
            (*branch.header_pointer()).length = (length - 1) as u16;

            (removed_key, removed_child)
        }
    }

    /// Rotates one key/child from `children[key_index]` through `keys[key_index]` into `children[key_index + 1]`.
    ///
    /// # Safety
    /// `parent` must have `BranchNode` children, `key_index < parent.length()`, and exclusive access.
    pub(crate) unsafe fn rotate_from_left<K, V>(parent: BranchPointer<K, V>, key_index: usize) {
        // SAFETY: Caller guarantees exclusive access and branch children.
        unsafe {
            let left = Self::child_at(parent, key_index).unwrap_branch();
            let right = Self::child_at(parent, key_index + 1).unwrap_branch();
            let parent_separator = parent.keys_pointer().add(key_index).read();

            let left_length = Self::length(left);
            let right_length = Self::length(right);
            debug_assert!(left_length > branch_minimum::<K>());
            debug_assert!(right_length < BranchLayout::<K, V>::CAPACITY);

            let promoted = left.keys_pointer().add(left_length - 1).read();
            let moved_child = *left.children_pointer().add(left_length);
            (*left.header_pointer()).length = (left_length - 1) as u16;

            let right_keys = right.keys_pointer();
            let right_children = right.children_pointer();
            if right_length > 0 {
                ptr::copy(right_keys, right_keys.add(1), right_length);
            }
            ptr::copy(right_children, right_children.add(1), right_length + 1);
            right_keys.write(parent_separator);
            right_children.write(moved_child);
            (*right.header_pointer()).length = (right_length + 1) as u16;

            parent.keys_pointer().add(key_index).write(promoted);
        }
    }

    /// Rotates one key/child from `children[key_index + 1]` through `keys[key_index]` into `children[key_index]`.
    ///
    /// # Safety
    /// `parent` must have `BranchNode` children, `key_index < parent.length()`, and exclusive access.
    pub(crate) unsafe fn rotate_from_right<K, V>(parent: BranchPointer<K, V>, key_index: usize) {
        // SAFETY: Caller guarantees exclusive access and branch children.
        unsafe {
            let left = Self::child_at(parent, key_index).unwrap_branch();
            let right = Self::child_at(parent, key_index + 1).unwrap_branch();
            let parent_separator = parent.keys_pointer().add(key_index).read();

            let left_length = Self::length(left);
            let right_length = Self::length(right);
            debug_assert!(right_length > branch_minimum::<K>());
            debug_assert!(left_length < BranchLayout::<K, V>::CAPACITY);

            let right_keys = right.keys_pointer();
            let right_children = right.children_pointer();
            let promoted = right_keys.read();
            let moved_child = *right_children;

            let new_right_length = right_length - 1;
            if new_right_length > 0 {
                ptr::copy(right_keys.add(1), right_keys, new_right_length);
            }
            ptr::copy(right_children.add(1), right_children, new_right_length + 1);
            (*right.header_pointer()).length = new_right_length as u16;

            left.keys_pointer().add(left_length).write(parent_separator);
            left.children_pointer()
                .add(left_length + 1)
                .write(moved_child);
            (*left.header_pointer()).length = (left_length + 1) as u16;

            parent.keys_pointer().add(key_index).write(promoted);
        }
    }

    /// Merges `parent_separator` and all keys/children from `right` into the back of `left`.
    ///
    /// # Safety
    /// `left` and `right` must be distinct, exclusively accessible branches of the same
    /// height with `left.length + 1 + right.length <= BranchLayout::CAPACITY`.
    pub(crate) unsafe fn merge_from_right<K, V>(
        left: BranchPointer<K, V>,
        right: BranchPointer<K, V>,
        parent_separator: K,
    ) {
        debug_assert_ne!(left, right);
        // SAFETY: Distinct, exclusively accessible branches.
        unsafe {
            let left_length = Self::length(left);
            let right_length = Self::length(right);
            debug_assert!(left_length + 1 + right_length <= BranchLayout::<K, V>::CAPACITY);

            left.keys_pointer().add(left_length).write(parent_separator);
            if right_length > 0 {
                ptr::copy_nonoverlapping(
                    right.keys_pointer(),
                    left.keys_pointer().add(left_length + 1),
                    right_length,
                );
            }
            ptr::copy_nonoverlapping(
                right.children_pointer(),
                left.children_pointer().add(left_length + 1),
                right_length + 1,
            );

            let new_length = left_length + 1 + right_length;
            (*left.header_pointer()).length = new_length as u16;
            (*right.header_pointer()).length = 0;
        }
    }

    /// Evenly rebalances two same-height `BranchNode`s through `separator` when
    /// `left_length + 1 + right_length > branch_capacity`.
    /// Returns the new separator key between `left` and `right`. Zero clones, infallible.
    ///
    /// # Safety
    /// `left` and `right` must be distinct, exclusively accessible branches of the same height
    /// with `left_length + 1 + right_length > branch_capacity`.
    pub(crate) unsafe fn rebalance_pair<K, V>(
        left: BranchPointer<K, V>,
        separator: K,
        right: BranchPointer<K, V>,
    ) -> K {
        debug_assert_ne!(left, right);
        // SAFETY: Distinct, exclusively accessible branches.
        unsafe {
            let left_length = Self::length(left);
            let right_length = Self::length(right);
            let total_keys = left_length + 1 + right_length;
            debug_assert!(total_keys > branch_capacity::<K>());

            let target_left = (total_keys - 1) / 2;
            let target_right = total_keys - 1 - target_left;

            let left_keys = left.keys_pointer();
            let left_children = left.children_pointer();
            let right_keys = right.keys_pointer();
            let right_children = right.children_pointer();

            let new_separator: K;

            if left_length < target_left {
                // Pull `move_count` keys from `right` through `separator` into `left`.
                let move_count = target_left - left_length;
                left_keys.add(left_length).write(separator);
                if move_count > 1 {
                    ptr::copy_nonoverlapping(
                        right_keys,
                        left_keys.add(left_length + 1),
                        move_count - 1,
                    );
                }
                ptr::copy_nonoverlapping(
                    right_children,
                    left_children.add(left_length + 1),
                    move_count,
                );

                new_separator = right_keys.add(move_count - 1).read();

                if target_right > 0 {
                    ptr::copy(right_keys.add(move_count), right_keys, target_right);
                }
                ptr::copy(
                    right_children.add(move_count),
                    right_children,
                    target_right + 1,
                );

                (*left.header_pointer()).length = target_left as u16;
                (*right.header_pointer()).length = target_right as u16;
            } else if left_length > target_left {
                // Push `move_count` keys from `left` through `separator` into `right`.
                let move_count = left_length - target_left;
                if right_length > 0 {
                    ptr::copy(right_keys, right_keys.add(move_count), right_length);
                }
                ptr::copy(
                    right_children,
                    right_children.add(move_count),
                    right_length + 1,
                );

                right_keys.add(move_count - 1).write(separator);
                if move_count > 1 {
                    ptr::copy_nonoverlapping(
                        left_keys.add(target_left + 1),
                        right_keys,
                        move_count - 1,
                    );
                }
                ptr::copy_nonoverlapping(
                    left_children.add(target_left + 1),
                    right_children,
                    move_count,
                );

                new_separator = left_keys.add(target_left).read();

                (*left.header_pointer()).length = target_left as u16;
                (*right.header_pointer()).length = target_right as u16;
            } else {
                new_separator = separator;
            }

            new_separator
        }
    }

    /// Moves `keys[start_child..end_child]` and `children[start_child..=end_child]` out of
    /// `source` into either an unwrapped single child (at `height - 1`) or a newly allocated
    /// `BranchNode` (at `height`).
    ///
    /// # Safety
    /// Caller must transfer ownership of the moved keys and children and never drop them via `source`.
    unsafe fn extract_subtree<K, V>(
        source: BranchPointer<K, V>,
        height: usize,
        start_child: usize,
        end_child: usize,
    ) -> (NodePointer<K, V>, usize) {
        debug_assert!(start_child <= end_child);
        if start_child == end_child {
            // SAFETY: `start_child <= source.length`.
            return (unsafe { Self::child_at(source, start_child) }, height - 1);
        }

        let key_count = end_child - start_child;
        let destination = Self::allocate::<K, V>(height as u16);
        // SAFETY: Moving `key_count` keys and `key_count + 1` children from `source` to `destination`.
        unsafe {
            ptr::copy_nonoverlapping(
                source.keys_pointer().add(start_child),
                destination.keys_pointer(),
                key_count,
            );
            ptr::copy_nonoverlapping(
                source.children_pointer().add(start_child),
                destination.children_pointer(),
                key_count + 1,
            );
            (*destination.header_pointer()).length = key_count as u16;
        }
        (NodePointer::Branch(destination), height)
    }

    /// Consumes `branch` after its `child_index` subtree has already been detached, splitting the
    /// remaining sibling children and adjacent separator keys into left and right pieces and
    /// deallocating `branch`.
    ///
    /// # Safety
    /// `branch` must be uniquely owned, `child_index <= branch.length`, and `children[child_index]`
    /// must already be owned elsewhere (so it is not touched here).
    pub(crate) unsafe fn dissolve_around_child<K, V>(
        branch: BranchPointer<K, V>,
        height: usize,
        child_index: usize,
    ) -> DissolvedBranch<K, V> {
        // SAFETY: Caller guarantees unique ownership and that `children[child_index]` was detached.
        unsafe {
            let branch_length = Self::length(branch);
            debug_assert!(child_index <= branch_length);

            let left_subtree = (child_index > 0)
                .then(|| Self::extract_subtree(branch, height, 0, child_index - 1));
            let right_subtree = (child_index < branch_length)
                .then(|| Self::extract_subtree(branch, height, child_index + 1, branch_length));
            let left_separator =
                (child_index > 0).then(|| branch.keys_pointer().add(child_index - 1).read());
            let right_separator =
                (child_index < branch_length).then(|| branch.keys_pointer().add(child_index).read());

            (*branch.header_pointer()).length = 0;
            Self::deallocate(branch);

            DissolvedBranch {
                left_subtree,
                left_separator,
                right_separator,
                right_subtree,
            }
        }
    }
}
