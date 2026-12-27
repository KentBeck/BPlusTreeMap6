//! O(log N) structural `TreeStorage::join` / `split_off` and O(N) streaming `BulkBuilder`.
//!
//! All raw node manipulation for bulk tree construction, tree joining, and spine splitting
//! lives here inside `src/node/` so `src/ops.rs` and `src/map.rs` stay `#[forbid(unsafe_code)]`.

use core::borrow::Borrow;
use core::cell::Cell;
use core::cmp::Ordering;
use core::ptr;

use super::TreeStorage;
use super::handles::MAXIMUM_PATH_DEPTH;
use super::raw::{
    BranchNode, BranchPointer, LeafNode, LeafPointer, NodePointer, branch_capacity, branch_minimum,
    leaf_capacity, leaf_minimum,
};
use crate::search::{search_branch_child, search_leaf_keys};

/// Descends from `node` down leftmost children to find its leftmost `LeafPointer`.
///
/// # Safety
/// `node` must be a valid root of a subtree.
#[inline]
unsafe fn leftmost_leaf<K, V>(mut node: NodePointer<K, V>) -> LeafPointer<K, V> {
    loop {
        match node {
            NodePointer::Leaf(leaf) => return leaf,
            NodePointer::Branch(branch) => {
                // SAFETY: `branch` is valid and has at least 1 child.
                node = unsafe { BranchNode::child_at(branch, 0) };
            }
        }
    }
}

/// Descends from `node` down rightmost children to find its rightmost `LeafPointer`.
///
/// # Safety
/// `node` must be a valid root of a subtree.
#[inline]
unsafe fn rightmost_leaf<K, V>(mut node: NodePointer<K, V>) -> LeafPointer<K, V> {
    loop {
        match node {
            NodePointer::Leaf(leaf) => return leaf,
            NodePointer::Branch(branch) => {
                // SAFETY: `branch` is valid and has `length + 1` children.
                node = unsafe {
                    let last = BranchNode::length(branch);
                    BranchNode::child_at(branch, last)
                };
            }
        }
    }
}

/// Counts total entries across a doubly-linked leaf chain starting at `first`.
///
/// # Safety
/// `first` must be the head of a valid, null-terminated leaf chain.
#[inline]
unsafe fn count_leaf_chain<K, V>(first: Option<LeafPointer<K, V>>) -> usize {
    let mut total = 0usize;
    let mut current = first;
    while let Some(leaf) = current {
        // SAFETY: `leaf` is valid in the chain.
        unsafe {
            total += LeafNode::length(leaf);
            current = LeafNode::next(leaf);
        }
    }
    total
}

/// Returns a reference to the key that will become `right[0]` after `rebalance_leaf_pair`.
///
/// Allows cloning the post-rebalance separator *before* mutating either leaf (panic safety).
///
/// # Safety
/// `left` and `right` must be valid leaves with `left.length + right.length > leaf_capacity`.
#[inline]
unsafe fn leaf_rebalance_separator_key<'a, K, V>(
    left: LeafPointer<K, V>,
    right: LeafPointer<K, V>,
) -> &'a K {
    // SAFETY: Caller guarantees valid leaves with `left_length + right_length > leaf_capacity >= 4`.
    unsafe {
        let left_length = LeafNode::length(left);
        let right_length = LeafNode::length(right);
        let target_left = (left_length + right_length) / 2;
        if left_length < target_left {
            LeafNode::key_at(right, target_left - left_length)
        } else if left_length > target_left {
            LeafNode::key_at(left, target_left)
        } else {
            LeafNode::key_at(right, 0)
        }
    }
}

/// Evenly rebalances two adjacent leaves whose combined length exceeds `leaf_capacity`,
/// ensuring both leaves end with `>= leaf_minimum` and `<= leaf_capacity` entries.
///
/// # Safety
/// `left` and `right` must be distinct, exclusively accessible leaves with
/// `left.length + right.length > leaf_capacity`.
unsafe fn rebalance_leaf_pair<K, V>(left: LeafPointer<K, V>, right: LeafPointer<K, V>) {
    debug_assert_ne!(left, right);
    // SAFETY: Caller guarantees exclusive access to both distinct leaves.
    unsafe {
        let left_length = LeafNode::length(left);
        let right_length = LeafNode::length(right);
        let total = left_length + right_length;
        debug_assert!(total > leaf_capacity::<K, V>());
        let target_left = total / 2;
        let target_right = total - target_left;

        if left_length < target_left {
            let move_count = target_left - left_length;
            LeafNode::copy_entries_nonoverlapping(right, 0, left, left_length, move_count);
            LeafNode::shift_entries(right, move_count, 0, target_right);
        } else if left_length > target_left {
            let move_count = left_length - target_left;
            LeafNode::shift_entries(right, 0, move_count, right_length);
            LeafNode::copy_entries_nonoverlapping(left, target_left, right, 0, move_count);
        }

        (*left.header_pointer()).length = target_left as u16;
        (*right.header_pointer()).length = target_right as u16;
    }
}

/// Evenly rebalances two same-height `BranchNode`s through `separator` when
/// `left_length + 1 + right_length > branch_capacity`.
/// Returns the new separator key between `left` and `right`. Zero clones, infallible.
///
/// # Safety
/// `left` and `right` must be distinct, exclusively accessible branches of the same height
/// with `left_length + 1 + right_length > branch_capacity`.
unsafe fn rebalance_branch_pair<K, V>(
    left: BranchPointer<K, V>,
    separator: K,
    right: BranchPointer<K, V>,
) -> K {
    debug_assert_ne!(left, right);
    // SAFETY: Distinct, exclusively accessible branches.
    unsafe {
        let left_length = BranchNode::length(left);
        let right_length = BranchNode::length(right);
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
                ptr::copy_nonoverlapping(right_keys, left_keys.add(left_length + 1), move_count - 1);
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
            ptr::copy_nonoverlapping(left_children.add(target_left + 1), right_children, move_count);

            new_separator = left_keys.add(target_left).read();

            (*left.header_pointer()).length = target_left as u16;
            (*right.header_pointer()).length = target_right as u16;
        } else {
            new_separator = separator;
        }

        new_separator
    }
}

/// Outcome of joining two same-height subtrees (mirrors `InsertRes` in `Bulk.lean`).
enum JoinResult<K, V> {
    /// Merged into a single node of the same height.
    Same(NodePointer<K, V>),
    /// Produced two valid nodes of the same height separated by `separator`.
    Split(NodePointer<K, V>, K, NodePointer<K, V>),
}

/// Joins two same-height nodes `left` and `right` (either root may be underfull, `length >= 1`).
///
/// When joining leaves, `separator` is `None` iff `left.length + right.length <= leaf_capacity`,
/// and otherwise holds the pre-cloned separator (already equal to the post-rebalance `right[0]`
/// if rebalancing occurs). Mirrors `joinSameHeight` in `verification/BPlusTree/Bulk.lean`.
///
/// # Safety
/// `left` and `right` must be distinct, uniquely owned nodes of equal height with spliced leaf chain.
unsafe fn join_same_height<K, V>(
    left: NodePointer<K, V>,
    separator: Option<K>,
    right: NodePointer<K, V>,
    last_leaf: &mut LeafPointer<K, V>,
) -> JoinResult<K, V> {
    match (left, right) {
        (NodePointer::Leaf(left), NodePointer::Leaf(right)) => {
            // SAFETY: `left` and `right` are distinct, exclusively accessible adjacent leaves.
            unsafe {
                let left_length = LeafNode::length(left);
                let right_length = LeafNode::length(right);
                if left_length + right_length <= leaf_capacity::<K, V>() {
                    LeafNode::merge_from_right(left, right);
                    if *last_leaf == right {
                        *last_leaf = left;
                    }
                    LeafNode::deallocate(right);
                    JoinResult::Same(NodePointer::Leaf(left))
                } else {
                    if left_length < leaf_minimum::<K, V>() || right_length < leaf_minimum::<K, V>()
                    {
                        rebalance_leaf_pair(left, right);
                    }
                    JoinResult::Split(
                        NodePointer::Leaf(left),
                        separator.expect("precomputed leaf separator"),
                        NodePointer::Leaf(right),
                    )
                }
            }
        }
        (NodePointer::Branch(left), NodePointer::Branch(right)) => {
            let separator = separator.expect("branch join requires separator");
            // SAFETY: `left` and `right` are distinct, exclusively accessible same-height branches.
            unsafe {
                let left_length = BranchNode::length(left);
                let right_length = BranchNode::length(right);
                if left_length + 1 + right_length <= branch_capacity::<K>() {
                    BranchNode::merge_from_right(left, right, separator);
                    BranchNode::deallocate(right);
                    JoinResult::Same(NodePointer::Branch(left))
                } else if left_length < branch_minimum::<K>()
                    || right_length < branch_minimum::<K>()
                {
                    let new_separator = rebalance_branch_pair(left, separator, right);
                    JoinResult::Split(
                        NodePointer::Branch(left),
                        new_separator,
                        NodePointer::Branch(right),
                    )
                } else {
                    JoinResult::Split(
                        NodePointer::Branch(left),
                        separator,
                        NodePointer::Branch(right),
                    )
                }
            }
        }
        _ => unreachable!("join_same_height requires equal-height nodes"),
    }
}

/// Replaces `branch.children[index]` with `left_child`, inserts `(child_separator, right_child)`
/// at `index`, and splits `branch` if full. Mirrors `branchInsertSplit` in
/// `verification/BPlusTree/Bulk.lean`.
///
/// # Safety
/// `branch`, `left_child`, and `right_child` are exclusively owned and `index <= branch.length`.
unsafe fn branch_insert_split<K, V>(
    branch: BranchPointer<K, V>,
    index: usize,
    left_child: NodePointer<K, V>,
    child_separator: K,
    right_child: NodePointer<K, V>,
) -> JoinResult<K, V> {
    // SAFETY: Caller guarantees exclusive ownership of `branch`, `left_child`, and `right_child`.
    unsafe {
        branch.children_pointer().add(index).write(left_child.to_erased());
        if !BranchNode::is_full(branch) {
            BranchNode::insert_at(branch, index, child_separator, right_child);
            JoinResult::Same(NodePointer::Branch(branch))
        } else {
            let (promoted, right_branch) =
                BranchNode::split_and_insert(branch, index, child_separator, right_child);
            JoinResult::Split(
                NodePointer::Branch(branch),
                promoted,
                NodePointer::Branch(right_branch),
            )
        }
    }
}

/// Descends `height_difference` levels down `left`'s rightmost spine, joins with `right`,
/// and propagates splits upward. Mirrors `joinRight` in `verification/BPlusTree/Bulk.lean`.
///
/// # Safety
/// `left` has height `right_height + height_difference`; `left` and `right` are uniquely owned
/// with spliced leaf chain.
unsafe fn join_right<K, V>(
    height_difference: usize,
    left: NodePointer<K, V>,
    separator: Option<K>,
    right: NodePointer<K, V>,
    last_leaf: &mut LeafPointer<K, V>,
) -> JoinResult<K, V> {
    if height_difference == 0 {
        // SAFETY: `left` and `right` have equal height.
        return unsafe { join_same_height(left, separator, right, last_leaf) };
    }
    let NodePointer::Branch(branch) = left else {
        unreachable!("expected BranchNode while descending right spine");
    };
    // SAFETY: `branch` is uniquely owned and `last_index <= branch.length`.
    let (last_index, last_child) = unsafe {
        let last_index = BranchNode::length(branch);
        (last_index, BranchNode::child_at(branch, last_index))
    };
    // SAFETY: `last_child` has height `right_height + (height_difference - 1)`.
    match unsafe { join_right(height_difference - 1, last_child, separator, right, last_leaf) } {
        JoinResult::Same(merged) => {
            // SAFETY: `branch` and `merged` are uniquely owned.
            unsafe {
                branch
                    .children_pointer()
                    .add(last_index)
                    .write(merged.to_erased());
            }
            JoinResult::Same(NodePointer::Branch(branch))
        }
        JoinResult::Split(left_child, child_separator, right_child) => {
            // SAFETY: `branch`, `left_child`, and `right_child` are uniquely owned.
            unsafe { branch_insert_split(branch, last_index, left_child, child_separator, right_child) }
        }
    }
}

/// Descends `height_difference` levels down `right`'s leftmost spine, joins with `left`,
/// and propagates splits upward. Mirrors `joinLeft` in `verification/BPlusTree/Bulk.lean`.
///
/// # Safety
/// `right` has height `left_height + height_difference`; `left` and `right` are uniquely owned
/// with spliced leaf chain.
unsafe fn join_left<K, V>(
    height_difference: usize,
    left: NodePointer<K, V>,
    separator: Option<K>,
    right: NodePointer<K, V>,
    last_leaf: &mut LeafPointer<K, V>,
) -> JoinResult<K, V> {
    if height_difference == 0 {
        // SAFETY: `left` and `right` have equal height.
        return unsafe { join_same_height(left, separator, right, last_leaf) };
    }
    let NodePointer::Branch(branch) = right else {
        unreachable!("expected BranchNode while descending left spine");
    };
    // SAFETY: `branch` is uniquely owned and has at least 1 child.
    let first_child = unsafe { BranchNode::child_at(branch, 0) };
    // SAFETY: `first_child` has height `left_height + (height_difference - 1)`.
    match unsafe { join_left(height_difference - 1, left, separator, first_child, last_leaf) } {
        JoinResult::Same(merged) => {
            // SAFETY: `branch` and `merged` are uniquely owned.
            unsafe {
                branch.children_pointer().write(merged.to_erased());
            }
            JoinResult::Same(NodePointer::Branch(branch))
        }
        JoinResult::Split(left_child, child_separator, right_child) => {
            // SAFETY: `branch`, `left_child`, and `right_child` are uniquely owned.
            unsafe { branch_insert_split(branch, 0, left_child, child_separator, right_child) }
        }
    }
}

/// Joins two key-disjoint B+ trees (`all keys in left < all keys in right`) in $O(\log N)$ time,
/// optionally reusing an already-owned separator `owned_separator` (e.g. a spine key from
/// `split_off`) to avoid cloning `K` whenever no leaf rebalance is needed.
///
/// Allows either input tree's root node to be underfull (`length >= 1`, possibly `< minimum`), as
/// long as every non-root node in both trees satisfies `>= minimum`. Panic-safe with respect to
/// `K::clone`: any required key clone completes before `left` or `right` is disarmed.
fn join_trees_with_separator<K: Clone, V>(
    mut left: TreeStorage<K, V>,
    owned_separator: Option<K>,
    mut right: TreeStorage<K, V>,
) -> TreeStorage<K, V> {
    let Some(left_root) = left.root else {
        return right;
    };
    let Some(right_root) = right.root else {
        return left;
    };

    let left_first = left.first_leaf.expect("non-empty left first_leaf");
    let left_last = left.last_leaf.expect("non-empty left last_leaf");
    let right_first = right.first_leaf.expect("non-empty right first_leaf");
    let mut last_leaf = right.last_leaf.expect("non-empty right last_leaf");
    let total_length = left.length + right.length;
    let left_height = left.height;
    let right_height = right.height;

    // Prepare the exact separator needed BEFORE disarming `left`/`right`, so any panicking
    // `K::clone` leaves both trees completely intact and leak-free (and leaf merges clone 0 keys).
    let separator = if left_height == 0 || right_height == 0 {
        // SAFETY: `left_last` and `right_first` are valid non-empty leaves in `left`/`right`.
        unsafe {
            let left_length = LeafNode::length(left_last);
            let right_length = LeafNode::length(right_first);
            if left_length + right_length <= leaf_capacity::<K, V>() {
                None
            } else if left_length < leaf_minimum::<K, V>() || right_length < leaf_minimum::<K, V>()
            {
                Some(leaf_rebalance_separator_key(left_last, right_first).clone())
            } else {
                Some(owned_separator.unwrap_or_else(|| LeafNode::key_at(right_first, 0).clone()))
            }
        }
    } else {
        // SAFETY: `right_first` is a valid non-empty leaf in `right`.
        Some(owned_separator.unwrap_or_else(|| unsafe { LeafNode::key_at(right_first, 0).clone() }))
    };

    // Disarm both source containers so `Drop` will not double-free their nodes.
    // Every step below is infallible (zero `K::clone` calls).
    left.root = None;
    left.first_leaf = None;
    left.last_leaf = None;
    left.length = 0;
    left.height = 0;

    right.root = None;
    right.first_leaf = None;
    right.last_leaf = None;
    right.length = 0;
    right.height = 0;

    // Splice the doubly-linked leaf chain: `left_last <-> right_first`.
    // SAFETY: `left_last` and `right_first` are distinct leaves from disjoint trees.
    unsafe {
        (*left_last.header_pointer()).next = Some(right_first);
        (*right_first.header_pointer()).previous = Some(left_last);
    }

    let (maximum_height, result) = match left_height.cmp(&right_height) {
        Ordering::Equal => (
            left_height,
            // SAFETY: `left_root` and `right_root` are uniquely owned same-height roots.
            unsafe { join_same_height(left_root, separator, right_root, &mut last_leaf) },
        ),
        Ordering::Greater => (
            left_height,
            // SAFETY: `left_root` has height `right_height + (left_height - right_height)`.
            unsafe {
                join_right(
                    left_height - right_height,
                    left_root,
                    separator,
                    right_root,
                    &mut last_leaf,
                )
            },
        ),
        Ordering::Less => (
            right_height,
            // SAFETY: `right_root` has height `left_height + (right_height - left_height)`.
            unsafe {
                join_left(
                    right_height - left_height,
                    left_root,
                    separator,
                    right_root,
                    &mut last_leaf,
                )
            },
        ),
    };

    match result {
        JoinResult::Same(root) => TreeStorage::from_parts(
            Some(root),
            Some(left_first),
            Some(last_leaf),
            total_length,
            maximum_height,
        ),
        JoinResult::Split(left_child, child_separator, right_child) => {
            let new_height = maximum_height + 1;
            // SAFETY: `left_child` and `right_child` are valid height-`maximum_height` roots
            // separated by `child_separator`.
            let new_root = unsafe {
                BranchNode::new_root(new_height as u16, left_child, child_separator, right_child)
            };
            TreeStorage::from_parts(
                Some(NodePointer::Branch(new_root)),
                Some(left_first),
                Some(last_leaf),
                total_length,
                new_height,
            )
        }
    }
}

impl<K, V> TreeStorage<K, V> {
    /// Joins two non-empty, key-disjoint B+ trees (`all keys in self < all keys in right`) in
    /// $O(\log N)$ time.
    ///
    /// Allows either input tree's root node to be underfull (`length >= 1`, possibly `< minimum`),
    /// as long as every non-root node in both trees satisfies `>= minimum`. The returned tree is
    /// guaranteed to satisfy all B+ tree invariants.
    pub(crate) fn join(self, right: Self) -> Self
    where
        K: Clone,
    {
        join_trees_with_separator(self, None, right)
    }

    /// Splits `self` at `key` in $O(\log N)$ structural work (+ leaf-chain count for `length`),
    /// leaving all keys `< key` in `self` and returning a new `TreeStorage` with all keys `>= key`.
    pub(crate) fn split_off<Q>(&mut self, key: &Q) -> Self
    where
        K: Borrow<Q> + Ord + Clone,
        Q: Ord + ?Sized,
    {
        let Some(root) = self.root else {
            return TreeStorage::new();
        };

        // Fast paths when `key` falls outside `[first, last]`.
        // SAFETY: `first_leaf` and `last_leaf` are valid non-empty leaves.
        unsafe {
            let first = self.first_leaf.unwrap();
            if LeafNode::key_at(first, 0).borrow().cmp(key) != Ordering::Less {
                return core::mem::replace(self, TreeStorage::new());
            }
            let last = self.last_leaf.unwrap();
            let last_length = LeafNode::length(last);
            if LeafNode::key_at(last, last_length - 1).borrow().cmp(key) == Ordering::Less {
                return TreeStorage::new();
            }
        }

        let total_length = self.length;
        let height = self.height;
        let disarmed = Cell::new(false);

        struct StorageDisarmGuard<'a, K, V> {
            storage: &'a mut TreeStorage<K, V>,
            disarmed: &'a Cell<bool>,
        }
        impl<K, V> Drop for StorageDisarmGuard<'_, K, V> {
            fn drop(&mut self) {
                if self.disarmed.get() {
                    self.storage.root = None;
                    self.storage.first_leaf = None;
                    self.storage.last_leaf = None;
                    self.storage.length = 0;
                    self.storage.height = 0;
                }
            }
        }

        let (mut left_tree, mut right_tree) = {
            let guard = StorageDisarmGuard {
                storage: self,
                disarmed: &disarmed,
            };
            // SAFETY: `root` is the unique root of `self` at `height`.
            let split_result = unsafe { split_off_node(root, height, key, guard.disarmed) };
            drop(guard);
            split_result
        };

        // Count exact element count in `right_tree` via its leaf chain (~2k hops for 50k items)
        // and derive `left_tree.length = total_length - right_length`.
        // SAFETY: `right_tree` is a valid tree with a null-terminated leaf chain.
        let right_length = unsafe { count_leaf_chain(right_tree.first_leaf) };
        right_tree.length = right_length;
        left_tree.length = total_length - right_length;

        *self = left_tree;
        right_tree
    }
}

/// Wraps a detached subtree (`root` at `height`) into a `TreeStorage` with detached leaf edges.
///
/// # Safety
/// `root` must be a uniquely owned subtree whose non-root nodes satisfy minimum occupancy.
unsafe fn wrap_piece<K, V>(root: NodePointer<K, V>, height: usize) -> TreeStorage<K, V> {
    // SAFETY: Caller guarantees unique ownership of `root`.
    unsafe {
        let first = leftmost_leaf(root);
        let last = rightmost_leaf(root);
        (*first.header_pointer()).previous = None;
        (*last.header_pointer()).next = None;
        TreeStorage::from_parts(Some(root), Some(first), Some(last), 0, height)
    }
}

/// Builds a `TreeStorage` piece from a slice of `BranchNode` slots:
/// `children[start_child..=end_child]` and `keys[start_child..end_child]` (at `height >= 1`).
///
/// # Safety
/// Caller moves ownership of `keys[start_child..end_child]` and `children[start_child..=end_child]`
/// out of `source` and will not drop them again in `source`.
unsafe fn build_branch_piece<K, V>(
    source: BranchPointer<K, V>,
    height: usize,
    start_child: usize,
    end_child: usize,
) -> TreeStorage<K, V> {
    debug_assert!(start_child <= end_child);
    if start_child == end_child {
        // Single child: unwrap to height - 1.
        // SAFETY: `start_child <= source.length`.
        let child = unsafe { BranchNode::child_at(source, start_child) };
        // SAFETY: `child` is uniquely owned now.
        return unsafe { wrap_piece(child, height - 1) };
    }

    let key_count = end_child - start_child;
    let destination = BranchNode::allocate::<K, V>(height as u16);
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
        wrap_piece(NodePointer::Branch(destination), height)
    }
}

/// Recursively splits `node` (at `height`) at `key` into `(keys < key, keys >= key)`.
///
/// Mirrors `Node.splitOff` in `verification/BPlusTree/Bulk.lean`. All `Ord::cmp` comparisons run
/// read-only on the way down before `disarmed` flips to `true` at the split leaf; if a later
/// `K::clone` panics on the way up, `SplitBranchGuard` frees every unprocessed sibling subtree
/// cleanly without leaks or double drops.
///
/// # Safety
/// `node` is the unique root of a valid height-`height` subtree owned by the caller's `TreeStorage`.
unsafe fn split_off_node<K, Q, V>(
    node: NodePointer<K, V>,
    height: usize,
    key: &Q,
    disarmed: &Cell<bool>,
) -> (TreeStorage<K, V>, TreeStorage<K, V>)
where
    K: Borrow<Q> + Ord + Clone,
    Q: Ord + ?Sized,
{
    match node {
        NodePointer::Leaf(split_leaf) => {
            // SAFETY: `split_leaf` is valid and readable; no nodes have been mutated yet.
            let split_index = unsafe {
                match search_leaf_keys(LeafNode::keys(split_leaf), key) {
                    Ok(index) | Err(index) => index,
                }
            };
            // All `Ord::cmp` comparisons succeeded; commit to mutating and disarm outer storage.
            disarmed.set(true);

            // SAFETY: `split_leaf` is uniquely owned now.
            unsafe {
                let leaf_length = LeafNode::length(split_leaf);
                if split_index == 0 {
                    (
                        TreeStorage::new(),
                        wrap_piece(NodePointer::Leaf(split_leaf), 0),
                    )
                } else if split_index == leaf_length {
                    (
                        wrap_piece(NodePointer::Leaf(split_leaf), 0),
                        TreeStorage::new(),
                    )
                } else {
                    let right_leaf = LeafNode::allocate::<K, V>();
                    let right_length = leaf_length - split_index;
                    LeafNode::copy_entries_nonoverlapping(
                        split_leaf,
                        split_index,
                        right_leaf,
                        0,
                        right_length,
                    );
                    (*split_leaf.header_pointer()).length = split_index as u16;
                    (*right_leaf.header_pointer()).length = right_length as u16;
                    (
                        wrap_piece(NodePointer::Leaf(split_leaf), 0),
                        wrap_piece(NodePointer::Leaf(right_leaf), 0),
                    )
                }
            }
        }
        NodePointer::Branch(branch) => {
            // SAFETY: `branch` is valid for shared reads; no mutations happen until the leaf returns.
            let (child_index, child) = unsafe {
                let index = search_branch_child(BranchNode::keys(branch), key);
                (index, BranchNode::child_at(branch, index))
            };

            struct SplitBranchGuard<'a, K, V> {
                disarmed: &'a Cell<bool>,
                branch: Option<BranchPointer<K, V>>,
                skip_child: usize,
            }
            impl<K, V> Drop for SplitBranchGuard<'_, K, V> {
                fn drop(&mut self) {
                    if !self.disarmed.get() {
                        return;
                    }
                    if let Some(branch) = self.branch.take() {
                        // SAFETY: `storage` is disarmed and `skip_child` was already consumed
                        // below; drop every remaining sibling subtree and free `branch`.
                        unsafe {
                            let length = BranchNode::length(branch);
                            for index in 0..=length {
                                if index != self.skip_child {
                                    BranchNode::child_at(branch, index).drop_subtree();
                                }
                            }
                            BranchNode::deallocate(branch);
                        }
                    }
                }
            }

            let mut guard = SplitBranchGuard {
                disarmed,
                branch: Some(branch),
                skip_child: child_index,
            };

            // SAFETY: `child` has height `height - 1`.
            let (left_tree, right_tree) =
                unsafe { split_off_node(child, height - 1, key, disarmed) };

            // Disarm guard and immediately transfer all pieces + owned separators out of `branch`.
            guard.branch = None;
            // SAFETY: `branch` is uniquely owned and `child_index` was consumed by recursion.
            let (left_piece, left_separator, right_separator, right_piece) = unsafe {
                let branch_length = BranchNode::length(branch);
                let left_piece = if child_index > 0 {
                    build_branch_piece(branch, height, 0, child_index - 1)
                } else {
                    TreeStorage::new()
                };
                let right_piece = if child_index < branch_length {
                    build_branch_piece(branch, height, child_index + 1, branch_length)
                } else {
                    TreeStorage::new()
                };
                let left_separator = (child_index > 0)
                    .then(|| branch.keys_pointer().add(child_index - 1).read());
                let right_separator = (child_index < branch_length)
                    .then(|| branch.keys_pointer().add(child_index).read());
                (*branch.header_pointer()).length = 0;
                BranchNode::deallocate(branch);
                (left_piece, left_separator, right_separator, right_piece)
            };

            let left_result = join_trees_with_separator(left_piece, left_separator, left_tree);
            let right_result = join_trees_with_separator(right_tree, right_separator, right_piece);
            (left_result, right_result)
        }
    }
}

/// Streaming $O(N)$ bottom-up bulk builder for ascending `(K, V)` sequences.
///
/// Packs entries directly into `LeafNode`s at 100% fill without binary searches or shifts,
/// maintaining a valid `TreeStorage` on the right spine at every step (so early panic drops
/// everything cleanly without leaks). On `finish()`, rebalances the final `LeafNode` if
/// underfull so every B+ tree invariant holds.
pub(crate) struct BulkBuilder<K, V> {
    storage: TreeStorage<K, V>,
    /// Cached rightmost `BranchNode` at each height `1..=height` for O(1) appends.
    right_spine: [Option<BranchPointer<K, V>>; MAXIMUM_PATH_DEPTH],
}

impl<K, V> BulkBuilder<K, V> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self {
            storage: TreeStorage::new(),
            right_spine: [None; MAXIMUM_PATH_DEPTH],
        }
    }

    /// Appends `(key, value)` assuming `key` is strictly greater than every previously pushed key.
    ///
    /// Does not require `K: Ord` (used by `Clone` when streaming from an already-sorted leaf chain).
    #[inline]
    pub(crate) fn push_ascending(&mut self, key: K, value: V)
    where
        K: Clone,
    {
        let Some(last_leaf) = self.storage.last_leaf else {
            self.storage.insert_first_entry(key, value);
            return;
        };

        // SAFETY: `last_leaf` is a valid non-empty leaf in `self.storage`.
        unsafe {
            let length = LeafNode::length(last_leaf);
            if length < leaf_capacity::<K, V>() {
                last_leaf.keys_pointer().add(length).write(key);
                last_leaf.values_pointer().add(length).write(value);
                (*last_leaf.header_pointer()).length = (length + 1) as u16;
                self.storage.length += 1;
                return;
            }

            // Current leaf is full: allocate a fresh rightmost leaf and append to right spine.
            // Clone separator FIRST for panic safety.
            let separator = key.clone();
            let new_leaf = LeafNode::allocate::<K, V>();
            new_leaf.keys_pointer().write(key);
            new_leaf.values_pointer().write(value);
            (*new_leaf.header_pointer()).length = 1;

            (*last_leaf.header_pointer()).next = Some(new_leaf);
            (*new_leaf.header_pointer()).previous = Some(last_leaf);
            self.storage.last_leaf = Some(new_leaf);
            self.storage.length += 1;

            self.append_right_child(
                1,
                NodePointer::Leaf(last_leaf),
                separator,
                NodePointer::Leaf(new_leaf),
            );
        }
    }

    /// Attempts to push `(key, value)` assuming ascending order.
    ///
    /// - If `key > last_key`: appends in $O(1)$ amortized and returns `Ok(())`.
    /// - If `key == last_key`: overwrites the last value in place and returns `Ok(())`.
    /// - If `key < last_key`: returns `Err((key, value))` without mutating the builder,
    ///   signaling the caller to call `finish()` and fall back to normal `insert()`.
    #[inline]
    pub(crate) fn try_push_sorted(&mut self, key: K, value: V) -> Result<(), (K, V)>
    where
        K: Ord + Clone,
    {
        if let Some(last_leaf) = self.storage.last_leaf {
            // SAFETY: `last_leaf` is a valid non-empty leaf in `self.storage`.
            unsafe {
                let length = LeafNode::length(last_leaf);
                match key.cmp(LeafNode::key_at(last_leaf, length - 1)) {
                    Ordering::Less => return Err((key, value)),
                    Ordering::Equal => {
                        LeafNode::replace_value(last_leaf, length - 1, value);
                        return Ok(());
                    }
                    Ordering::Greater => {}
                }
            }
        }
        self.push_ascending(key, value);
        Ok(())
    }

    /// Appends `(separator, right_node)` to the rightmost `BranchNode` at `level` (`>= 1`),
    /// allocating a new rightmost `BranchNode` (or growing the root) when full.
    ///
    /// # Safety
    /// `left_node` and `right_node` are valid adjacent nodes at height `level - 1`.
    unsafe fn append_right_child(
        &mut self,
        mut level: usize,
        mut left_node: NodePointer<K, V>,
        mut separator: K,
        mut right_node: NodePointer<K, V>,
    ) {
        loop {
            match self.right_spine[level] {
                None => {
                    // Grow tree height by 1 with a new root `BranchNode`.
                    // SAFETY: `left_node` and `right_node` are valid roots of the two halves.
                    let new_root = unsafe {
                        BranchNode::new_root(level as u16, left_node, separator, right_node)
                    };
                    self.storage.root = Some(NodePointer::Branch(new_root));
                    self.storage.height = level;
                    self.right_spine[level] = Some(new_root);
                    return;
                }
                Some(branch) => {
                    // SAFETY: `branch` is the rightmost `BranchNode` at `level`.
                    unsafe {
                        let length = BranchNode::length(branch);
                        if length < branch_capacity::<K>() {
                            branch.keys_pointer().add(length).write(separator);
                            branch
                                .children_pointer()
                                .add(length + 1)
                                .write(right_node.to_erased());
                            (*branch.header_pointer()).length = (length + 1) as u16;
                            return;
                        }

                        // `branch` is full: split evenly with `BranchNode::split_and_insert`
                        // so every `BranchNode` keeps `>= branch_minimum` keys at every step.
                        let (promoted, right_branch) =
                            BranchNode::split_and_insert(branch, length, separator, right_node);
                        self.right_spine[level] = Some(right_branch);
                        left_node = NodePointer::Branch(branch);
                        separator = promoted;
                        right_node = NodePointer::Branch(right_branch);
                        level += 1;
                    }
                }
            }
        }
    }

    /// Finalizes the bulk-built tree, rebalancing the rightmost `LeafNode` if it has fewer
    /// than `leaf_minimum` entries so every B+ tree invariant holds.
    pub(crate) fn finish(self) -> TreeStorage<K, V>
    where
        K: Clone,
    {
        if self.storage.height == 0 {
            return self.storage;
        }

        // Because `append_right_child` uses `BranchNode::split_and_insert` on branch overflow,
        // EVERY `BranchNode` already satisfies `>= branch_minimum`! Only the rightmost `LeafNode`
        // may have `1..leaf_minimum` entries.
        let last_leaf = self.storage.last_leaf.expect("non-empty last_leaf");
        // SAFETY: `last_leaf` is a non-root leaf (`height >= 1`), so its `previous` sibling exists
        // and is full (`leaf_capacity` entries).
        unsafe {
            if LeafNode::length(last_leaf) < leaf_minimum::<K, V>() {
                let previous_leaf = LeafNode::previous(last_leaf).expect("non-root leaf has previous");
                let parent = self.right_spine[1].expect("height >= 1 has level-1 right spine");
                let parent_length = BranchNode::length(parent);
                // Clone the new separator FIRST for panic safety, then rebalance evenly.
                let new_separator = leaf_rebalance_separator_key(previous_leaf, last_leaf).clone();
                rebalance_leaf_pair(previous_leaf, last_leaf);
                BranchNode::replace_key(parent, parent_length - 1, new_separator);
            }
        }

        self.storage
    }
}
