//! O(log N) structural `join_trees` / `split_off` and O(N) streaming `BulkBuilder`.
//!
//! All raw node manipulation for bulk tree construction, tree joining, and spine splitting
//! lives here inside `src/node/` so `src/ops.rs` and `src/map.rs` stay `#[forbid(unsafe_code)]`.

use core::borrow::Borrow;
use core::cell::Cell;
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

/// Returns a reference to the key that will become `right_ptr[0]` after `rebalance_leaf_pair`.
///
/// Allows cloning the post-rebalance separator *before* mutating either leaf (panic safety).
///
/// # Safety
/// `left_ptr` and `right_ptr` must be valid leaves with `left.len + right.len > leaf_cap`.
#[inline]
unsafe fn leaf_rebalance_sep_key<'a, K, V>(
    left_ptr: LeafPtr<K, V>,
    right_ptr: LeafPtr<K, V>,
) -> &'a K {
    // SAFETY: Caller guarantees valid leaves with `l_len + r_len > leaf_cap >= 4`.
    unsafe {
        let l_len = LeafNode::len(left_ptr);
        let r_len = LeafNode::len(right_ptr);
        let target_left = (l_len + r_len) / 2;
        if l_len < target_left {
            LeafNode::key_at(right_ptr, target_left - l_len)
        } else if l_len > target_left {
            LeafNode::key_at(left_ptr, target_left)
        } else {
            LeafNode::key_at(right_ptr, 0)
        }
    }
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

/// Outcome of joining two same-height subtrees (mirrors `InsertRes` in `Bulk.lean`).
enum JoinRes<K, V> {
    /// Merged into a single node of the same height.
    Same(NodePtr<K, V>),
    /// Produced two valid nodes of the same height separated by `sep`.
    Split(NodePtr<K, V>, K, NodePtr<K, V>),
}

/// Joins two same-height nodes `l` and `r` (either root may be underfull, `len >= 1`).
///
/// When joining leaves, `sep` is `None` iff `l.len + r.len <= leaf_cap`, and otherwise holds
/// the pre-cloned separator (already equal to the post-rebalance `r[0]` if rebalancing occurs).
/// Mirrors `joinSameHeight` in `verification/BPlusTree/Bulk.lean`.
///
/// # Safety
/// `l` and `r` must be distinct, uniquely owned nodes of equal height with spliced leaf chain.
unsafe fn join_same_height<K, V>(
    l: NodePtr<K, V>,
    sep: Option<K>,
    r: NodePtr<K, V>,
    last_leaf: &mut LeafPtr<K, V>,
) -> JoinRes<K, V> {
    match (l, r) {
        (NodePtr::Leaf(l), NodePtr::Leaf(r)) => {
            // SAFETY: `l` and `r` are distinct, exclusively accessible adjacent leaves.
            unsafe {
                let l_len = LeafNode::len(l);
                let r_len = LeafNode::len(r);
                if l_len + r_len <= leaf_cap::<K, V>() {
                    LeafNode::merge_from_right(l, r);
                    if *last_leaf == r {
                        *last_leaf = l;
                    }
                    LeafNode::dealloc(r);
                    JoinRes::Same(NodePtr::Leaf(l))
                } else {
                    if l_len < leaf_min::<K, V>() || r_len < leaf_min::<K, V>() {
                        rebalance_leaf_pair(l, r);
                    }
                    JoinRes::Split(
                        NodePtr::Leaf(l),
                        sep.expect("precomputed leaf separator"),
                        NodePtr::Leaf(r),
                    )
                }
            }
        }
        (NodePtr::Branch(l), NodePtr::Branch(r)) => {
            let sep = sep.expect("branch join requires separator");
            // SAFETY: `l` and `r` are distinct, exclusively accessible same-height branches.
            unsafe {
                let l_len = BranchNode::len(l);
                let r_len = BranchNode::len(r);
                if l_len + 1 + r_len <= branch_cap::<K>() {
                    BranchNode::merge_from_right(l, r, sep);
                    BranchNode::dealloc(r);
                    JoinRes::Same(NodePtr::Branch(l))
                } else if l_len < branch_min::<K>() || r_len < branch_min::<K>() {
                    let new_sep = rebalance_branch_pair(l, sep, r);
                    JoinRes::Split(NodePtr::Branch(l), new_sep, NodePtr::Branch(r))
                } else {
                    JoinRes::Split(NodePtr::Branch(l), sep, NodePtr::Branch(r))
                }
            }
        }
        _ => unreachable!("join_same_height requires equal-height nodes"),
    }
}

/// Replaces `b.children[idx]` with `c_l`, inserts `(c_sep, c_r)` at `idx`, and splits `b` if full.
/// Mirrors `branchInsertSplit` in `verification/BPlusTree/Bulk.lean`.
///
/// # Safety
/// `b`, `c_l`, and `c_r` are exclusively owned and `idx <= b.len`.
unsafe fn branch_insert_split<K, V>(
    b: BranchPtr<K, V>,
    idx: usize,
    c_l: NodePtr<K, V>,
    c_sep: K,
    c_r: NodePtr<K, V>,
) -> JoinRes<K, V> {
    // SAFETY: Caller guarantees exclusive ownership of `b`, `c_l`, and `c_r`.
    unsafe {
        b.children_ptr().add(idx).write(c_l.to_erased());
        c_l.set_parent(Some(b));
        if !BranchNode::is_full(b) {
            BranchNode::insert_at(b, idx, c_sep, c_r);
            JoinRes::Same(NodePtr::Branch(b))
        } else {
            let (promoted, right_b) = BranchNode::split_and_insert(b, idx, c_sep, c_r);
            JoinRes::Split(NodePtr::Branch(b), promoted, NodePtr::Branch(right_b))
        }
    }
}

/// Descends `diff` levels down `l`'s rightmost spine, joins with `r`, and propagates splits upward.
/// Mirrors `joinRight` in `verification/BPlusTree/Bulk.lean`.
///
/// # Safety
/// `l` has height `r_height + diff`; `l` and `r` are uniquely owned with spliced leaf chain.
unsafe fn join_right<K, V>(
    diff: usize,
    l: NodePtr<K, V>,
    sep: Option<K>,
    r: NodePtr<K, V>,
    last_leaf: &mut LeafPtr<K, V>,
) -> JoinRes<K, V> {
    if diff == 0 {
        // SAFETY: `l` and `r` have equal height.
        return unsafe { join_same_height(l, sep, r, last_leaf) };
    }
    let NodePtr::Branch(b) = l else {
        unreachable!("expected BranchNode while descending right spine");
    };
    // SAFETY: `b` is uniquely owned and `last_idx <= b.len`.
    let (last_idx, last_child) = unsafe {
        let last_idx = BranchNode::len(b);
        (last_idx, BranchNode::child_at(b, last_idx))
    };
    // SAFETY: `last_child` has height `r_height + (diff - 1)`.
    match unsafe { join_right(diff - 1, last_child, sep, r, last_leaf) } {
        JoinRes::Same(merged) => {
            // SAFETY: `b` and `merged` are uniquely owned.
            unsafe {
                b.children_ptr().add(last_idx).write(merged.to_erased());
                merged.set_parent(Some(b));
            }
            JoinRes::Same(NodePtr::Branch(b))
        }
        JoinRes::Split(c_l, c_sep, c_r) => {
            // SAFETY: `b`, `c_l`, and `c_r` are uniquely owned.
            unsafe { branch_insert_split(b, last_idx, c_l, c_sep, c_r) }
        }
    }
}

/// Descends `diff` levels down `r`'s leftmost spine, joins with `l`, and propagates splits upward.
/// Mirrors `joinLeft` in `verification/BPlusTree/Bulk.lean`.
///
/// # Safety
/// `r` has height `l_height + diff`; `l` and `r` are uniquely owned with spliced leaf chain.
unsafe fn join_left<K, V>(
    diff: usize,
    l: NodePtr<K, V>,
    sep: Option<K>,
    r: NodePtr<K, V>,
    last_leaf: &mut LeafPtr<K, V>,
) -> JoinRes<K, V> {
    if diff == 0 {
        // SAFETY: `l` and `r` have equal height.
        return unsafe { join_same_height(l, sep, r, last_leaf) };
    }
    let NodePtr::Branch(b) = r else {
        unreachable!("expected BranchNode while descending left spine");
    };
    // SAFETY: `b` is uniquely owned and has at least 1 child.
    let first_child = unsafe { BranchNode::child_at(b, 0) };
    // SAFETY: `first_child` has height `l_height + (diff - 1)`.
    match unsafe { join_left(diff - 1, l, sep, first_child, last_leaf) } {
        JoinRes::Same(merged) => {
            // SAFETY: `b` and `merged` are uniquely owned.
            unsafe {
                b.children_ptr().write(merged.to_erased());
                merged.set_parent(Some(b));
            }
            JoinRes::Same(NodePtr::Branch(b))
        }
        JoinRes::Split(c_l, c_sep, c_r) => {
            // SAFETY: `b`, `c_l`, and `c_r` are uniquely owned.
            unsafe { branch_insert_split(b, 0, c_l, c_sep, c_r) }
        }
    }
}

/// Joins two key-disjoint B+ trees (`all keys in left < all keys in right`) in $O(\log N)$ time,
/// optionally reusing an already-owned fence separator `owned_sep` (`left < owned_sep <= right`).
///
/// Allows either input tree's root node to be underfull (`len >= 1`, possibly `< min`), as long
/// as every non-root node in both trees satisfies `>= min`. Panic-safe against panicking
/// `K::clone`: any required key clone completes before `left` or `right` is disarmed.
fn join_trees_with_sep<K: Clone, V>(
    mut left: TreeStorage<K, V>,
    owned_sep: Option<K>,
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
    let mut last_leaf = right.last_leaf.expect("non-empty right last_leaf");
    let total_len = left.len + right.len;
    let l_height = left.height;
    let r_height = right.height;

    // Prepare the exact separator needed BEFORE disarming `left`/`right`, so any panicking
    // `K::clone` leaves both trees completely intact and leak-free (and leaf merges clone 0 keys).
    let sep = if l_height == 0 || r_height == 0 {
        // SAFETY: `l_last` and `r_first` are valid non-empty leaves in `left`/`right`.
        unsafe {
            let ll = LeafNode::len(l_last);
            let rl = LeafNode::len(r_first);
            if ll + rl <= leaf_cap::<K, V>() {
                None
            } else if ll < leaf_min::<K, V>() || rl < leaf_min::<K, V>() {
                Some(leaf_rebalance_sep_key(l_last, r_first).clone())
            } else {
                Some(owned_sep.unwrap_or_else(|| LeafNode::key_at(r_first, 0).clone()))
            }
        }
    } else {
        // SAFETY: `r_first` is a valid non-empty leaf in `right`.
        Some(owned_sep.unwrap_or_else(|| unsafe { LeafNode::key_at(r_first, 0).clone() }))
    };

    // Disarm both source containers so `Drop` will not double-free their nodes.
    // Every step below is infallible (zero `K::clone` calls).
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

    let (max_h, res) = match l_height.cmp(&r_height) {
        Ordering::Equal => (
            l_height,
            // SAFETY: `left_root` and `right_root` are uniquely owned same-height roots.
            unsafe { join_same_height(left_root, sep, right_root, &mut last_leaf) },
        ),
        Ordering::Greater => (
            l_height,
            // SAFETY: `left_root` has height `r_height + (l_height - r_height)`.
            unsafe { join_right(l_height - r_height, left_root, sep, right_root, &mut last_leaf) },
        ),
        Ordering::Less => (
            r_height,
            // SAFETY: `right_root` has height `l_height + (r_height - l_height)`.
            unsafe { join_left(r_height - l_height, left_root, sep, right_root, &mut last_leaf) },
        ),
    };

    match res {
        JoinRes::Same(root) => {
            // SAFETY: `root` is the unique root of the joined tree.
            unsafe { root.set_parent(None) };
            TreeStorage {
                root: Some(root),
                first_leaf: Some(l_first),
                last_leaf: Some(last_leaf),
                len: total_len,
                height: max_h,
            }
        }
        JoinRes::Split(c_l, c_sep, c_r) => {
            let new_h = max_h + 1;
            // SAFETY: `c_l` and `c_r` are valid height-`max_h` roots separated by `c_sep`.
            let new_root = unsafe { BranchNode::new_root(new_h as u16, c_l, c_sep, c_r) };
            TreeStorage {
                root: Some(NodePtr::Branch(new_root)),
                first_leaf: Some(l_first),
                last_leaf: Some(last_leaf),
                len: total_len,
                height: new_h,
            }
        }
    }
}

/// Joins two non-empty, key-disjoint B+ trees (`all keys in left < all keys in right`) in
/// $O(\log N)$ time.
///
/// Allows either input tree's root node to be underfull (`len >= 1`, possibly `< min`), as long
/// as every non-root node in both trees satisfies `>= min`. The returned tree is guaranteed to
/// satisfy all B+ tree invariants.
pub(crate) fn join_trees<K: Clone, V>(
    left: TreeStorage<K, V>,
    right: TreeStorage<K, V>,
) -> TreeStorage<K, V> {
    join_trees_with_sep(left, None, right)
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
    node: NodePtr<K, V>,
    height: usize,
    key: &Q,
    disarmed: &Cell<bool>,
) -> (TreeStorage<K, V>, TreeStorage<K, V>)
where
    K: Borrow<Q> + Ord + Clone,
    Q: Ord + ?Sized,
{
    match node {
        NodePtr::Leaf(split_leaf) => {
            // SAFETY: `split_leaf` is valid and readable; no nodes have been mutated yet.
            let split_idx = unsafe {
                match search_leaf_keys(LeafNode::keys(split_leaf), key) {
                    Ok(i) | Err(i) => i,
                }
            };
            // All `Ord::cmp` comparisons succeeded; commit to mutating and disarm outer storage.
            disarmed.set(true);

            // SAFETY: `split_leaf` is uniquely owned now.
            unsafe {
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
            }
        }
        NodePtr::Branch(b) => {
            // SAFETY: `b` is valid for shared reads; no mutations happen until the leaf returns.
            let (child_idx, child) = unsafe {
                let idx = search_branch_child(BranchNode::keys(b), key);
                (idx, BranchNode::child_at(b, idx))
            };

            struct SplitBranchGuard<'a, K, V> {
                disarmed: &'a Cell<bool>,
                branch: Option<BranchPtr<K, V>>,
                skip_child: usize,
            }
            impl<K, V> Drop for SplitBranchGuard<'_, K, V> {
                fn drop(&mut self) {
                    if !self.disarmed.get() {
                        return;
                    }
                    if let Some(b_ptr) = self.branch.take() {
                        // SAFETY: `storage` is disarmed and `skip_child` was already consumed
                        // below; drop every remaining sibling subtree and free `b_ptr`.
                        unsafe {
                            let len = BranchNode::len(b_ptr);
                            for i in 0..=len {
                                if i != self.skip_child {
                                    BranchNode::child_at(b_ptr, i).drop_subtree();
                                }
                            }
                            BranchNode::dealloc(b_ptr);
                        }
                    }
                }
            }

            let mut guard = SplitBranchGuard {
                disarmed,
                branch: Some(b),
                skip_child: child_idx,
            };

            // SAFETY: `child` has height `height - 1`.
            let (left_acc, right_acc) = unsafe { split_off_node(child, height - 1, key, disarmed) };

            // Disarm guard and immediately transfer all pieces + owned separators out of `b`.
            guard.branch = None;
            // SAFETY: `b` is uniquely owned and `child_idx` was consumed by recursion.
            let (left_piece, left_sep, right_sep, right_piece) = unsafe {
                let b_len = BranchNode::len(b);
                let left_piece = if child_idx > 0 {
                    build_branch_piece(b, height, 0, child_idx - 1)
                } else {
                    TreeStorage::new()
                };
                let right_piece = if child_idx < b_len {
                    build_branch_piece(b, height, child_idx + 1, b_len)
                } else {
                    TreeStorage::new()
                };
                let left_sep = (child_idx > 0).then(|| b.keys_ptr().add(child_idx - 1).read());
                let right_sep = (child_idx < b_len).then(|| b.keys_ptr().add(child_idx).read());
                (*b.hdr_ptr()).len = 0;
                BranchNode::dealloc(b);
                (left_piece, left_sep, right_sep, right_piece)
            };

            let left_res = join_trees_with_sep(left_piece, left_sep, left_acc);
            let right_res = join_trees_with_sep(right_acc, right_sep, right_piece);
            (left_res, right_res)
        }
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

    let total_len = storage.len;
    let height = storage.height;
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
                self.storage.len = 0;
                self.storage.height = 0;
            }
        }
    }

    let (mut left_acc, mut right_acc) = {
        let guard = StorageDisarmGuard {
            storage,
            disarmed: &disarmed,
        };
        // SAFETY: `root` is the unique root of `storage` at `height`.
        let res = unsafe { split_off_node(root, height, key, guard.disarmed) };
        drop(guard);
        res
    };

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
                // Clone the new separator FIRST for panic safety, then rebalance evenly.
                let new_sep = leaf_rebalance_sep_key(prev_leaf, last_leaf).clone();
                rebalance_leaf_pair(prev_leaf, last_leaf);
                BranchNode::replace_key(parent_ptr, parent_len - 1, new_sep);
            }
        }

        self.storage
    }
}
