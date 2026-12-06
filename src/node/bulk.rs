//! O(log N) structural `join_trees` / `split_off` and O(N) streaming `BulkBuilder`.
//!
//! All raw node manipulation for bulk tree construction, tree joining, and spine splitting
//! lives here inside `src/node/` so `src/ops.rs` and `src/map.rs` stay `#[forbid(unsafe_code)]`.

use core::borrow::Borrow;
use core::cmp::Ordering;
use core::ptr;

use super::TreeStorage;
use super::raw::{
    BranchNode, BranchPtr, LeafNode, LeafPtr, NodePtr, branch_cap, branch_min, leaf_cap, leaf_min,
};
use crate::search::{search_branch_child, search_leaf_keys};

/// Descends from `node` down leftmost children to find its leftmost `LeafPtr`.
///
/// # Safety
/// `node` must be a valid root of a subtree.
#[inline]
unsafe fn leftmost_leaf<K, V>(mut node: NodePtr<K, V>) -> LeafPtr<K, V> {
    loop {
        match node {
            NodePtr::Leaf(l) => return l,
            NodePtr::Branch(b) => {
                // SAFETY: `b` is valid and has at least 1 child.
                node = unsafe { BranchNode::child_at(b, 0) };
            }
        }
    }
}

/// Descends from `node` down rightmost children to find its rightmost `LeafPtr`.
///
/// # Safety
/// `node` must be a valid root of a subtree.
#[inline]
unsafe fn rightmost_leaf<K, V>(mut node: NodePtr<K, V>) -> LeafPtr<K, V> {
    loop {
        match node {
            NodePtr::Leaf(l) => return l,
            NodePtr::Branch(b) => {
                // SAFETY: `b` is valid and has `len + 1` children.
                node = unsafe {
                    let last = BranchNode::len(b);
                    BranchNode::child_at(b, last)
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
unsafe fn count_leaf_chain<K, V>(first: Option<LeafPtr<K, V>>) -> usize {
    let mut total = 0usize;
    let mut curr = first;
    while let Some(leaf) = curr {
        // SAFETY: `leaf` is valid in the chain.
        unsafe {
            total += LeafNode::len(leaf);
            curr = LeafNode::next(leaf);
        }
    }
    total
}

/// Evenly rebalances two adjacent leaves whose combined length exceeds `leaf_cap`,
/// ensuring both leaves end with `>= leaf_min` and `<= leaf_cap` entries.
///
/// # Safety
/// `left_ptr` and `right_ptr` must be distinct, exclusively accessible leaves with
/// `left.len + right.len > leaf_cap`.
unsafe fn rebalance_leaf_pair<K, V>(left_ptr: LeafPtr<K, V>, right_ptr: LeafPtr<K, V>) {
    debug_assert_ne!(left_ptr, right_ptr);
    // SAFETY: Caller guarantees exclusive access to both distinct leaves.
    unsafe {
        let l_len = LeafNode::len(left_ptr);
        let r_len = LeafNode::len(right_ptr);
        let total = l_len + r_len;
        debug_assert!(total > leaf_cap::<K, V>());
        let target_left = total / 2;
        let target_right = total - target_left;

        let lk = left_ptr.keys_ptr();
        let lv = left_ptr.vals_ptr();
        let rk = right_ptr.keys_ptr();
        let rv = right_ptr.vals_ptr();

        if l_len < target_left {
            let move_n = target_left - l_len;
            ptr::copy_nonoverlapping(rk, lk.add(l_len), move_n);
            ptr::copy_nonoverlapping(rv, lv.add(l_len), move_n);
            ptr::copy(rk.add(move_n), rk, target_right);
            ptr::copy(rv.add(move_n), rv, target_right);
        } else if l_len > target_left {
            let move_n = l_len - target_left;
            ptr::copy(rk, rk.add(move_n), r_len);
            ptr::copy(rv, rv.add(move_n), r_len);
            ptr::copy_nonoverlapping(lk.add(target_left), rk, move_n);
            ptr::copy_nonoverlapping(lv.add(target_left), rv, move_n);
        }

        (*left_ptr.hdr_ptr()).len = target_left as u16;
        (*right_ptr.hdr_ptr()).len = target_right as u16;
    }
}

/// Prepends all entries from `left_ptr` to the front of `right_ptr`, emptying `left_ptr`
/// and unlinking `left_ptr` from the leaf chain. Caller deallocates `left_ptr`.
///
/// # Safety
/// `left_ptr` and `right_ptr` must be distinct, exclusively accessible adjacent leaves
/// with `left.len + right.len <= leaf_cap`.
unsafe fn prepend_leaf_from_left<K, V>(left_ptr: LeafPtr<K, V>, right_ptr: LeafPtr<K, V>) {
    debug_assert_ne!(left_ptr, right_ptr);
    // SAFETY: Distinct, exclusively accessible leaves.
    unsafe {
        let l_len = LeafNode::len(left_ptr);
        let r_len = LeafNode::len(right_ptr);
        debug_assert!(l_len + r_len <= leaf_cap::<K, V>());

        if l_len > 0 {
            let rk = right_ptr.keys_ptr();
            let rv = right_ptr.vals_ptr();
            if r_len > 0 {
                ptr::copy(rk, rk.add(l_len), r_len);
                ptr::copy(rv, rv.add(l_len), r_len);
            }
            ptr::copy_nonoverlapping(left_ptr.keys_ptr(), rk, l_len);
            ptr::copy_nonoverlapping(left_ptr.vals_ptr(), rv, l_len);
            (*right_ptr.hdr_ptr()).len = (l_len + r_len) as u16;
            (*left_ptr.hdr_ptr()).len = 0;
        }

        let before = (*left_ptr.hdr_ptr()).prev;
        (*right_ptr.hdr_ptr()).prev = before;
        if let Some(before_ptr) = before {
            (*before_ptr.hdr_ptr()).next = Some(right_ptr);
        }
        (*left_ptr.hdr_ptr()).prev = None;
        (*left_ptr.hdr_ptr()).next = None;
    }
}

/// Evenly rebalances two same-height `BranchNode`s through `sep` when `l_len + 1 + r_len > branch_cap`.
/// Returns the new separator key between `left_ptr` and `right_ptr`. Zero clones, infallible.
///
/// # Safety
/// `left_ptr` and `right_ptr` must be distinct, exclusively accessible branches of the same height
/// with `l_len + 1 + r_len > branch_cap`.
unsafe fn rebalance_branch_pair<K, V>(
    left_ptr: BranchPtr<K, V>,
    sep: K,
    right_ptr: BranchPtr<K, V>,
) -> K {
    debug_assert_ne!(left_ptr, right_ptr);
    // SAFETY: Distinct, exclusively accessible branches.
    unsafe {
        let l_len = BranchNode::len(left_ptr);
        let r_len = BranchNode::len(right_ptr);
        let total_keys = l_len + 1 + r_len;
        debug_assert!(total_keys > branch_cap::<K>());

        let target_left = (total_keys - 1) / 2;
        let target_right = total_keys - 1 - target_left;

        let lk = left_ptr.keys_ptr();
        let lc = left_ptr.children_ptr();
        let rk = right_ptr.keys_ptr();
        let rc = right_ptr.children_ptr();

        let new_sep: K;

        if l_len < target_left {
            // Pull `move_k` keys from `right` through `sep` into `left`.
            let move_k = target_left - l_len;
            lk.add(l_len).write(sep);
            if move_k > 1 {
                ptr::copy_nonoverlapping(rk, lk.add(l_len + 1), move_k - 1);
            }
            ptr::copy_nonoverlapping(rc, lc.add(l_len + 1), move_k);

            new_sep = rk.add(move_k - 1).read();

            if target_right > 0 {
                ptr::copy(rk.add(move_k), rk, target_right);
            }
            ptr::copy(rc.add(move_k), rc, target_right + 1);

            (*left_ptr.hdr_ptr()).len = target_left as u16;
            (*right_ptr.hdr_ptr()).len = target_right as u16;
            BranchNode::sync_children_parents(left_ptr, l_len + 1, target_left + 1);
        } else if l_len > target_left {
            // Push `move_k` keys from `left` through `sep` into `right`.
            let move_k = l_len - target_left;
            if r_len > 0 {
                ptr::copy(rk, rk.add(move_k), r_len);
            }
            ptr::copy(rc, rc.add(move_k), r_len + 1);

            rk.add(move_k - 1).write(sep);
            if move_k > 1 {
                ptr::copy_nonoverlapping(lk.add(target_left + 1), rk, move_k - 1);
            }
            ptr::copy_nonoverlapping(lc.add(target_left + 1), rc, move_k);

            new_sep = lk.add(target_left).read();

            (*left_ptr.hdr_ptr()).len = target_left as u16;
            (*right_ptr.hdr_ptr()).len = target_right as u16;
            BranchNode::sync_children_parents(right_ptr, 0, move_k);
        } else {
            new_sep = sep;
        }

        new_sep
    }
}

/// Prepends all keys/children from `left_ptr` + `sep` to the front of `right_ptr`, emptying
/// `left_ptr`. Caller deallocates `left_ptr`.
///
/// # Safety
/// `left_ptr` and `right_ptr` must be distinct, exclusively accessible branches of the same
/// height with `left.len + 1 + right.len <= branch_cap`.
unsafe fn prepend_branch_from_left<K, V>(
    left_ptr: BranchPtr<K, V>,
    sep: K,
    right_ptr: BranchPtr<K, V>,
) {
    debug_assert_ne!(left_ptr, right_ptr);
    // SAFETY: Distinct, exclusively accessible branches.
    unsafe {
        let l_len = BranchNode::len(left_ptr);
        let r_len = BranchNode::len(right_ptr);
        debug_assert!(l_len + 1 + r_len <= branch_cap::<K>());

        let shift = l_len + 1;
        let rk = right_ptr.keys_ptr();
        let rc = right_ptr.children_ptr();
        if r_len > 0 {
            ptr::copy(rk, rk.add(shift), r_len);
        }
        ptr::copy(rc, rc.add(shift), r_len + 1);

        if l_len > 0 {
            ptr::copy_nonoverlapping(left_ptr.keys_ptr(), rk, l_len);
        }
        rk.add(l_len).write(sep);
        ptr::copy_nonoverlapping(left_ptr.children_ptr(), rc, l_len + 1);

        let new_len = l_len + 1 + r_len;
        (*right_ptr.hdr_ptr()).len = new_len as u16;
        (*left_ptr.hdr_ptr()).len = 0;

        BranchNode::sync_children_parents(right_ptr, 0, l_len + 1);
    }
}

/// Inserts `(sep, right_node)` after `left_node` into `parent` (at `insert_idx`), splitting
/// upward through ancestors and growing a new root if needed.
///
/// # Safety
/// `storage` owns `parent` (if `Some`), `left_node`, and `right_node`.
unsafe fn propagate_split_up<K, V>(
    storage: &mut TreeStorage<K, V>,
    mut parent: Option<BranchPtr<K, V>>,
    mut insert_idx: usize,
    mut left_node: NodePtr<K, V>,
    mut sep: K,
    mut right_node: NodePtr<K, V>,
) {
    while let Some(branch_ptr) = parent {
        // SAFETY: `branch_ptr` is exclusively owned by `storage`.
        unsafe {
            if !BranchNode::is_full(branch_ptr) {
                BranchNode::insert_at(branch_ptr, insert_idx, sep, right_node);
                return;
            }
            let grandparent = BranchNode::parent(branch_ptr);
            let gp_idx = match grandparent {
                Some(gp) => BranchNode::index_of_child(gp, branch_ptr.to_erased()),
                None => 0,
            };
            let (promoted, right_branch) =
                BranchNode::split_and_insert(branch_ptr, insert_idx, sep, right_node);
            parent = grandparent;
            insert_idx = gp_idx;
            left_node = NodePtr::Branch(branch_ptr);
            sep = promoted;
            right_node = NodePtr::Branch(right_branch);
        }
    }

    storage.height += 1;
    // SAFETY: `left_node` and `right_node` are valid roots of the two halves.
    let new_root =
        unsafe { BranchNode::new_root(storage.height as u16, left_node, sep, right_node) };
    storage.root = Some(NodePtr::Branch(new_root));
}

/// Prepends `(left_node, sep)` before `children[0]` of `parent_ptr`, splitting upward if full.
///
/// # Safety
/// `storage` owns `parent_ptr` and `left_node`, and `left_node` belongs strictly before
/// `parent_ptr.children[0]`.
unsafe fn prepend_to_parent_and_propagate<K, V>(
    storage: &mut TreeStorage<K, V>,
    parent_ptr: BranchPtr<K, V>,
    left_node: NodePtr<K, V>,
    sep: K,
) {
    // Swap `left_node` into `children[0]`, then insert `(sep, old_child0)` at key index 0.
    // SAFETY: `parent_ptr` has at least 1 child (`children[0]`).
    let old_child0 = unsafe {
        let old = BranchNode::child_at(parent_ptr, 0);
        parent_ptr.children_ptr().write(left_node.to_erased());
        left_node.set_parent(Some(parent_ptr));
        old
    };
    // SAFETY: `left_node` is now `children[0]`, and `old_child0` goes right after it at index 0.
    unsafe {
        propagate_split_up(storage, Some(parent_ptr), 0, left_node, sep, old_child0);
    }
}

/// Joins two non-empty, key-disjoint B+ trees (`all keys in left < all keys in right`) in
/// $O(\log N)$ time.
///
/// Allows either input tree's root node to be underfull (`len >= 1`, possibly `< min`), as long
/// as every non-root node in both trees satisfies `>= min`. The returned tree is guaranteed to
/// satisfy all B+ tree invariants.
pub(crate) fn join_trees<K: Clone, V>(
    mut left: TreeStorage<K, V>,
    mut right: TreeStorage<K, V>,
) -> TreeStorage<K, V> {
    let Some(left_root) = left.root else {
        return right;
    };
    let Some(right_root) = right.root else {
        return left;
    };

    let l_first = left.first_leaf.expect("non-empty left first_leaf");
    let l_last = left.last_leaf.expect("non-empty left last_leaf");
    let r_first = right.first_leaf.expect("non-empty right first_leaf");
    let r_last = right.last_leaf.expect("non-empty right last_leaf");
    let total_len = left.len + right.len;
    let l_height = left.height;
    let r_height = right.height;

    // Clone the initial separator BEFORE disarming `left`/`right` so a panicking `K::clone`
    // leaves both trees completely intact and leak-free.
    // SAFETY: `r_first` is a valid non-empty leaf in `right`.
    let sep = unsafe { LeafNode::key_at(r_first, 0).clone() };

    // Disarm both source containers so `Drop` will not double-free their nodes.
    left.root = None;
    left.first_leaf = None;
    left.last_leaf = None;
    left.len = 0;
    left.height = 0;

    right.root = None;
    right.first_leaf = None;
    right.last_leaf = None;
    right.len = 0;
    right.height = 0;

    // Splice the doubly-linked leaf chain: `l_last <-> r_first`.
    // SAFETY: `l_last` and `r_first` are distinct leaves from disjoint trees.
    unsafe {
        (*l_last.hdr_ptr()).next = Some(r_first);
        (*r_first.hdr_ptr()).prev = Some(l_last);
    }

    match l_height.cmp(&r_height) {
        Ordering::Equal => {
            if l_height == 0 {
                let (NodePtr::Leaf(l), NodePtr::Leaf(r)) = (left_root, right_root) else {
                    unreachable!("height 0 root must be LeafNode");
                };
                // SAFETY: `l` and `r` are distinct uniquely owned leaves.
                unsafe {
                    if LeafNode::len(l) + LeafNode::len(r) <= leaf_cap::<K, V>() {
                        LeafNode::merge_from_right(l, r);
                        LeafNode::dealloc(r);
                        TreeStorage {
                            root: Some(NodePtr::Leaf(l)),
                            first_leaf: Some(l),
                            last_leaf: Some(l),
                            len: total_len,
                            height: 0,
                        }
                    } else {
                        let root_sep = if LeafNode::len(l) < leaf_min::<K, V>()
                            || LeafNode::len(r) < leaf_min::<K, V>()
                        {
                            rebalance_leaf_pair(l, r);
                            LeafNode::key_at(r, 0).clone()
                        } else {
                            sep
                        };
                        let root_b =
                            BranchNode::new_root(1, NodePtr::Leaf(l), root_sep, NodePtr::Leaf(r));
                        TreeStorage {
                            root: Some(NodePtr::Branch(root_b)),
                            first_leaf: Some(l),
                            last_leaf: Some(r),
                            len: total_len,
                            height: 1,
                        }
                    }
                }
            } else {
                let (NodePtr::Branch(l), NodePtr::Branch(r)) = (left_root, right_root) else {
                    unreachable!("height > 0 root must be BranchNode");
                };
                // SAFETY: `l` and `r` are distinct uniquely owned branches of height `l_height`.
                unsafe {
                    if BranchNode::len(l) + 1 + BranchNode::len(r) <= branch_cap::<K>() {
                        BranchNode::merge_from_right(l, r, sep);
                        BranchNode::dealloc(r);
                        TreeStorage {
                            root: Some(NodePtr::Branch(l)),
                            first_leaf: Some(l_first),
                            last_leaf: Some(r_last),
                            len: total_len,
                            height: l_height,
                        }
                    } else {
                        let root_sep = if BranchNode::len(l) < branch_min::<K>()
                            || BranchNode::len(r) < branch_min::<K>()
                        {
                            rebalance_branch_pair(l, sep, r)
                        } else {
                            sep
                        };
                        let root_b = BranchNode::new_root(
                            (l_height + 1) as u16,
                            NodePtr::Branch(l),
                            root_sep,
                            NodePtr::Branch(r),
                        );
                        TreeStorage {
                            root: Some(NodePtr::Branch(root_b)),
                            first_leaf: Some(l_first),
                            last_leaf: Some(r_last),
                            len: total_len,
                            height: l_height + 1,
                        }
                    }
                }
            }
        }
        Ordering::Greater => {
            // `left` is taller: descend down `left`'s rightmost spine to height `r_height`.
            let mut result = TreeStorage {
                root: Some(left_root),
                first_leaf: Some(l_first),
                last_leaf: Some(r_last),
                len: total_len,
                height: l_height,
            };

            let mut curr = left_root;
            let mut curr_h = l_height;
            while curr_h > r_height {
                let NodePtr::Branch(b) = curr else {
                    unreachable!("expected BranchNode while descending spine");
                };
                // SAFETY: `b` is valid in `result`.
                curr = unsafe { BranchNode::child_at(b, BranchNode::len(b)) };
                curr_h -= 1;
            }

            if r_height == 0 {
                let (NodePtr::Leaf(target), NodePtr::Leaf(r)) = (curr, right_root) else {
                    unreachable!("height 0 nodes must be LeafNodes");
                };
                // SAFETY: `target` is a non-root leaf of `result`, `r` is uniquely owned.
                unsafe {
                    let parent_ptr = LeafNode::parent(target).expect("non-root target leaf");
                    let parent_len = BranchNode::len(parent_ptr);
                    if LeafNode::len(r) < leaf_min::<K, V>() {
                        if LeafNode::len(target) + LeafNode::len(r) <= leaf_cap::<K, V>() {
                            LeafNode::merge_from_right(target, r);
                            LeafNode::dealloc(r);
                            result.last_leaf = Some(target);
                        } else {
                            rebalance_leaf_pair(target, r);
                            let new_sep = LeafNode::key_at(r, 0).clone();
                            propagate_split_up(
                                &mut result,
                                Some(parent_ptr),
                                parent_len,
                                NodePtr::Leaf(target),
                                new_sep,
                                NodePtr::Leaf(r),
                            );
                        }
                    } else {
                        propagate_split_up(
                            &mut result,
                            Some(parent_ptr),
                            parent_len,
                            NodePtr::Leaf(target),
                            sep,
                            NodePtr::Leaf(r),
                        );
                    }
                }
            } else {
                let (NodePtr::Branch(target), NodePtr::Branch(r)) = (curr, right_root) else {
                    unreachable!("height > 0 nodes must be BranchNodes");
                };
                // SAFETY: `target` is a non-root branch of `result`, `r` is uniquely owned.
                unsafe {
                    let parent_ptr = BranchNode::parent(target).expect("non-root target branch");
                    let parent_len = BranchNode::len(parent_ptr);
                    if BranchNode::len(r) < branch_min::<K>() {
                        if BranchNode::len(target) + 1 + BranchNode::len(r) <= branch_cap::<K>() {
                            BranchNode::merge_from_right(target, r, sep);
                            BranchNode::dealloc(r);
                        } else {
                            let new_sep = rebalance_branch_pair(target, sep, r);
                            propagate_split_up(
                                &mut result,
                                Some(parent_ptr),
                                parent_len,
                                NodePtr::Branch(target),
                                new_sep,
                                NodePtr::Branch(r),
                            );
                        }
                    } else {
                        propagate_split_up(
                            &mut result,
                            Some(parent_ptr),
                            parent_len,
                            NodePtr::Branch(target),
                            sep,
                            NodePtr::Branch(r),
                        );
                    }
                }
            }

            result
        }
        Ordering::Less => {
            // `right` is taller: descend down `right`'s leftmost spine to height `l_height`.
            let mut result = TreeStorage {
                root: Some(right_root),
                first_leaf: Some(l_first),
                last_leaf: Some(r_last),
                len: total_len,
                height: r_height,
            };

            let mut curr = right_root;
            let mut curr_h = r_height;
            while curr_h > l_height {
                let NodePtr::Branch(b) = curr else {
                    unreachable!("expected BranchNode while descending spine");
                };
                // SAFETY: `b` is valid in `result`.
                curr = unsafe { BranchNode::child_at(b, 0) };
                curr_h -= 1;
            }

            if l_height == 0 {
                let (NodePtr::Leaf(l), NodePtr::Leaf(target)) = (left_root, curr) else {
                    unreachable!("height 0 nodes must be LeafNodes");
                };
                // SAFETY: `target` is a non-root leaf of `result`, `l` is uniquely owned.
                unsafe {
                    let parent_ptr = LeafNode::parent(target).expect("non-root target leaf");
                    if LeafNode::len(l) < leaf_min::<K, V>() {
                        if LeafNode::len(l) + LeafNode::len(target) <= leaf_cap::<K, V>() {
                            prepend_leaf_from_left(l, target);
                            LeafNode::dealloc(l);
                            result.first_leaf = Some(target);
                        } else {
                            rebalance_leaf_pair(l, target);
                            let new_sep = LeafNode::key_at(target, 0).clone();
                            prepend_to_parent_and_propagate(
                                &mut result,
                                parent_ptr,
                                NodePtr::Leaf(l),
                                new_sep,
                            );
                        }
                    } else {
                        prepend_to_parent_and_propagate(
                            &mut result,
                            parent_ptr,
                            NodePtr::Leaf(l),
                            sep,
                        );
                    }
                }
            } else {
                let (NodePtr::Branch(l), NodePtr::Branch(target)) = (left_root, curr) else {
                    unreachable!("height > 0 nodes must be BranchNodes");
                };
                // SAFETY: `target` is a non-root branch of `result`, `l` is uniquely owned.
                unsafe {
                    let parent_ptr = BranchNode::parent(target).expect("non-root target branch");
                    if BranchNode::len(l) < branch_min::<K>() {
                        if BranchNode::len(l) + 1 + BranchNode::len(target) <= branch_cap::<K>() {
                            prepend_branch_from_left(l, sep, target);
                            BranchNode::dealloc(l);
                        } else {
                            let new_sep = rebalance_branch_pair(l, sep, target);
                            prepend_to_parent_and_propagate(
                                &mut result,
                                parent_ptr,
                                NodePtr::Branch(l),
                                new_sep,
                            );
                        }
                    } else {
                        prepend_to_parent_and_propagate(
                            &mut result,
                            parent_ptr,
                            NodePtr::Branch(l),
                            sep,
                        );
                    }
                }
            }

            result
        }
    }
}

/// Wraps a detached subtree (`root` at `height`) into a `TreeStorage` with detached leaf edges.
///
/// # Safety
/// `root` must be a uniquely owned subtree whose non-root nodes satisfy min occupancy.
unsafe fn wrap_piece<K, V>(root: NodePtr<K, V>, height: usize) -> TreeStorage<K, V> {
    // SAFETY: Caller guarantees unique ownership of `root`.
    unsafe {
        root.set_parent(None);
        let first = leftmost_leaf(root);
        let last = rightmost_leaf(root);
        (*first.hdr_ptr()).prev = None;
        (*last.hdr_ptr()).next = None;
        TreeStorage {
            root: Some(root),
            first_leaf: Some(first),
            last_leaf: Some(last),
            len: 0,
            height,
        }
    }
}

/// Builds a `TreeStorage` piece from a slice of `BranchNode` slots:
/// `children[start_c..=end_c]` and `keys[start_c..end_c]` (at `height >= 1`).
///
/// # Safety
/// Caller moves ownership of `keys[start_c..end_c]` and `children[start_c..=end_c]` out of
/// `src` and will not drop them again in `src`.
unsafe fn build_branch_piece<K, V>(
    src: BranchPtr<K, V>,
    height: usize,
    start_c: usize,
    end_c: usize,
) -> TreeStorage<K, V> {
    debug_assert!(start_c <= end_c);
    if start_c == end_c {
        // Single child: unwrap to height - 1.
        // SAFETY: `start_c <= src.len`.
        let child = unsafe { BranchNode::child_at(src, start_c) };
        // SAFETY: `child` is uniquely owned now.
        return unsafe { wrap_piece(child, height - 1) };
    }

    let num_keys = end_c - start_c;
    let dst = BranchNode::alloc::<K, V>(height as u16);
    // SAFETY: Moving `num_keys` keys and `num_keys + 1` children from `src` to `dst`.
    unsafe {
        ptr::copy_nonoverlapping(src.keys_ptr().add(start_c), dst.keys_ptr(), num_keys);
        ptr::copy_nonoverlapping(
            src.children_ptr().add(start_c),
            dst.children_ptr(),
            num_keys + 1,
        );
        (*dst.hdr_ptr()).len = num_keys as u16;
        BranchNode::sync_children_parents(dst, 0, num_keys + 1);
        wrap_piece(NodePtr::Branch(dst), height)
    }
}

/// Splits `storage` at `key` in $O(\log N)$ structural work (+ leaf-chain count for `len`),
/// leaving all keys `< key` in `storage` and returning a new `TreeStorage` with all keys `>= key`.
pub(crate) fn split_off_storage<K, Q, V>(
    storage: &mut TreeStorage<K, V>,
    key: &Q,
) -> TreeStorage<K, V>
where
    K: Borrow<Q> + Ord + Clone,
    Q: Ord + ?Sized,
{
    let Some(root) = storage.root else {
        return TreeStorage::new();
    };

    // Fast paths when `key` falls outside `[first, last]`.
    // SAFETY: `first_leaf` and `last_leaf` are valid non-empty leaves.
    unsafe {
        let first = storage.first_leaf.unwrap();
        if LeafNode::key_at(first, 0).borrow().cmp(key) != Ordering::Less {
            return core::mem::replace(storage, TreeStorage::new());
        }
        let last = storage.last_leaf.unwrap();
        let last_len = LeafNode::len(last);
        if LeafNode::key_at(last, last_len - 1).borrow().cmp(key) == Ordering::Less {
            return TreeStorage::new();
        }
    }

    // Descend from `root` to the split leaf, recording `(branch_ptr, child_idx)` along the spine.
    // Max height <= 48 (stack-allocated, zero heap allocation).
    const MAX_H: usize = 48;
    let mut spine: [(BranchPtr<K, V>, usize); MAX_H] = [(BranchPtr::from_erased(root.to_erased()), 0); MAX_H];
    let mut spine_len = 0usize;

    let mut curr = root;
    let split_leaf = loop {
        match curr {
            NodePtr::Leaf(l) => break l,
            NodePtr::Branch(b) => {
                // SAFETY: `b` is valid in `storage`.
                let (child_idx, next) = unsafe {
                    let idx = search_branch_child(BranchNode::keys(b), key);
                    (idx, BranchNode::child_at(b, idx))
                };
                spine[spine_len] = (b, child_idx);
                spine_len += 1;
                curr = next;
            }
        }
    };

    // Compute the split slot inside `split_leaf` BEFORE disarming `storage` (so any panicking
    // `Ord::cmp` leaves `storage` 100% untouched!).
    // SAFETY: `split_leaf` is valid in `storage`.
    let split_idx = unsafe {
        match search_leaf_keys(LeafNode::keys(split_leaf), key) {
            Ok(i) | Err(i) => i,
        }
    };

    let total_len = storage.len;

    // Disarm `storage` while we restructure the spine pieces.
    storage.root = None;
    storage.first_leaf = None;
    storage.last_leaf = None;
    storage.len = 0;
    storage.height = 0;

    // Split `split_leaf` into `(left_acc, right_acc)`.
    // SAFETY: `split_leaf` is uniquely owned now.
    let (mut left_acc, mut right_acc) = unsafe {
        let leaf_len = LeafNode::len(split_leaf);
        if split_idx == 0 {
            (
                TreeStorage::new(),
                wrap_piece(NodePtr::Leaf(split_leaf), 0),
            )
        } else if split_idx == leaf_len {
            (
                wrap_piece(NodePtr::Leaf(split_leaf), 0),
                TreeStorage::new(),
            )
        } else {
            let right_leaf = LeafNode::alloc::<K, V>();
            let right_len = leaf_len - split_idx;
            ptr::copy_nonoverlapping(
                split_leaf.keys_ptr().add(split_idx),
                right_leaf.keys_ptr(),
                right_len,
            );
            ptr::copy_nonoverlapping(
                split_leaf.vals_ptr().add(split_idx),
                right_leaf.vals_ptr(),
                right_len,
            );
            (*split_leaf.hdr_ptr()).len = split_idx as u16;
            (*right_leaf.hdr_ptr()).len = right_len as u16;
            (
                wrap_piece(NodePtr::Leaf(split_leaf), 0),
                wrap_piece(NodePtr::Leaf(right_leaf), 0),
            )
        }
    };

    // Walk back up the recorded spine bottom-up, joining left/right sibling pieces in O(log N).
    for level in (0..spine_len).rev() {
        let (branch_ptr, child_idx) = spine[level];
        // SAFETY: `branch_ptr` is uniquely owned here.
        unsafe {
            let b_len = BranchNode::len(branch_ptr);
            let b_height = BranchNode::height(branch_ptr);

            let left_piece = if child_idx > 0 {
                build_branch_piece(branch_ptr, b_height, 0, child_idx - 1)
            } else {
                TreeStorage::new()
            };
            let right_piece = if child_idx < b_len {
                build_branch_piece(branch_ptr, b_height, child_idx + 1, b_len)
            } else {
                TreeStorage::new()
            };

            // Drop the 1 or 2 separator keys adjacent to `child_idx` that were not moved.
            if child_idx > 0 {
                ptr::drop_in_place(branch_ptr.keys_ptr().add(child_idx - 1));
            }
            if child_idx < b_len {
                ptr::drop_in_place(branch_ptr.keys_ptr().add(child_idx));
            }
            // All remaining keys were moved into `left_piece`/`right_piece`; free the shell.
            (*branch_ptr.hdr_ptr()).len = 0;
            BranchNode::dealloc(branch_ptr);

            left_acc = join_trees(left_piece, left_acc);
            right_acc = join_trees(right_acc, right_piece);
        }
    }

    // Count exact element count in `right_acc` via its leaf chain (~2k hops for 50k items)
    // and derive `left_acc.len = total_len - right_len`.
    // SAFETY: `right_acc` is a valid tree with a null-terminated leaf chain.
    let right_len = unsafe { count_leaf_chain(right_acc.first_leaf) };
    right_acc.len = right_len;
    left_acc.len = total_len - right_len;

    *storage = left_acc;
    right_acc
}

/// Streaming $O(N)$ bottom-up bulk builder for ascending `(K, V)` sequences.
///
/// Packs entries directly into `LeafNode`s at 100% fill without binary searches or shifts,
/// maintaining a valid `TreeStorage` on the right spine at every step (so early panic drops
/// everything cleanly without leaks). On `finish()`, rebalances the final leaf/branches if
/// underfull so every B+ tree invariant holds.
pub(crate) struct BulkBuilder<K, V> {
    storage: TreeStorage<K, V>,
    /// Cached rightmost `BranchNode` at each height `1..=height` for O(1) appends.
    right_spine: [Option<BranchPtr<K, V>>; 48],
}

impl<K, V> BulkBuilder<K, V> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self {
            storage: TreeStorage::new(),
            right_spine: [None; 48],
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
        let Some(last_leaf) = self.storage.last_leaf else {
            self.storage.insert_first_entry(key, value);
            return Ok(());
        };

        // SAFETY: `last_leaf` is a valid non-empty leaf in `self.storage`.
        unsafe {
            let len = LeafNode::len(last_leaf);
            match key.cmp(LeafNode::key_at(last_leaf, len - 1)) {
                Ordering::Less => return Err((key, value)),
                Ordering::Equal => {
                    LeafNode::replace_val(last_leaf, len - 1, value);
                    return Ok(());
                }
                Ordering::Greater => {}
            }

            if len < leaf_cap::<K, V>() {
                last_leaf.keys_ptr().add(len).write(key);
                last_leaf.vals_ptr().add(len).write(value);
                (*last_leaf.hdr_ptr()).len = (len + 1) as u16;
                self.storage.len += 1;
                return Ok(());
            }

            // Current leaf is full: allocate a fresh rightmost leaf and append to right spine.
            // Clone separator FIRST for panic safety.
            let sep = key.clone();
            let new_leaf = LeafNode::alloc::<K, V>();
            new_leaf.keys_ptr().write(key);
            new_leaf.vals_ptr().write(value);
            (*new_leaf.hdr_ptr()).len = 1;

            (*last_leaf.hdr_ptr()).next = Some(new_leaf);
            (*new_leaf.hdr_ptr()).prev = Some(last_leaf);
            self.storage.last_leaf = Some(new_leaf);
            self.storage.len += 1;

            self.append_right_child(1, NodePtr::Leaf(last_leaf), sep, NodePtr::Leaf(new_leaf));
        }

        Ok(())
    }

    /// Appends `(sep, right_node)` to the rightmost `BranchNode` at `level` (`>= 1`),
    /// allocating a new rightmost `BranchNode` (or growing the root) when full.
    ///
    /// # Safety
    /// `left_node` and `right_node` are valid adjacent nodes at height `level - 1`.
    unsafe fn append_right_child(
        &mut self,
        mut level: usize,
        mut left_node: NodePtr<K, V>,
        mut sep: K,
        mut right_node: NodePtr<K, V>,
    ) {
        loop {
            match self.right_spine[level] {
                None => {
                    // Grow tree height by 1 with a new root `BranchNode`.
                    // SAFETY: `left_node` and `right_node` are valid roots of the two halves.
                    let new_root = unsafe {
                        BranchNode::new_root(level as u16, left_node, sep, right_node)
                    };
                    self.storage.root = Some(NodePtr::Branch(new_root));
                    self.storage.height = level;
                    self.right_spine[level] = Some(new_root);
                    return;
                }
                Some(branch_ptr) => {
                    // SAFETY: `branch_ptr` is the rightmost `BranchNode` at `level`.
                    unsafe {
                        let len = BranchNode::len(branch_ptr);
                        if len < branch_cap::<K>() {
                            branch_ptr.keys_ptr().add(len).write(sep);
                            branch_ptr
                                .children_ptr()
                                .add(len + 1)
                                .write(right_node.to_erased());
                            (*branch_ptr.hdr_ptr()).len = (len + 1) as u16;
                            right_node.set_parent(Some(branch_ptr));
                            return;
                        }

                        // `branch_ptr` is full: promote `sep` upward and start a new rightmost
                        // `BranchNode` at `level` holding `right_node` as its sole child[0]
                        // (will be filled by subsequent appends, or rebalanced in `finish()`).
                        // Wait: to keep every intermediate node valid (>= 1 key) even on panic,
                        // split `branch_ptr` cleanly with `BranchNode::split_and_insert`!
                        let (promoted, right_branch) =
                            BranchNode::split_and_insert(branch_ptr, len, sep, right_node);
                        self.right_spine[level] = Some(right_branch);
                        left_node = NodePtr::Branch(branch_ptr);
                        sep = promoted;
                        right_node = NodePtr::Branch(right_branch);
                        level += 1;
                    }
                }
            }
        }
    }

    /// Finalizes the bulk-built tree, rebalancing the rightmost `LeafNode` if it has fewer
    /// than `leaf_min` entries so every B+ tree invariant holds.
    pub(crate) fn finish(self) -> TreeStorage<K, V>
    where
        K: Clone,
    {
        if self.storage.height == 0 {
            return self.storage;
        }

        // Because `append_right_child` uses `BranchNode::split_and_insert` on branch overflow,
        // EVERY `BranchNode` already satisfies `>= branch_min`! Only the rightmost `LeafNode`
        // may have `1..leaf_min` entries.
        let last_leaf = self.storage.last_leaf.expect("non-empty last_leaf");
        // SAFETY: `last_leaf` is a non-root leaf (`height >= 1`), so its `prev` sibling exists
        // and is full (`leaf_cap` entries).
        unsafe {
            if LeafNode::len(last_leaf) < leaf_min::<K, V>() {
                let prev_leaf = LeafNode::prev(last_leaf).expect("non-root leaf has prev");
                let parent_ptr = LeafNode::parent(last_leaf).expect("non-root leaf has parent");
                let parent_len = BranchNode::len(parent_ptr);
                // `prev_leaf` has `leaf_cap` entries and `last_leaf` has `>= 1`, so combined
                // total `> leaf_cap`. Rebalance evenly so both have `>= leaf_min`.
                rebalance_leaf_pair(prev_leaf, last_leaf);
                let new_sep = LeafNode::key_at(last_leaf, 0).clone();
                BranchNode::replace_key(parent_ptr, parent_len - 1, new_sep);
            }
        }

        self.storage
    }
}
