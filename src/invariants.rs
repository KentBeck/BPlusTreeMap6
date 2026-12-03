//! Safe full structural, ordering, fence-key, and pointer-graph invariant checker.

use alloc::vec::Vec;

use crate::map::BPlusTreeMap;
use crate::node::{LeafRef, NodeId, NodeRef, branch_cap, branch_min, leaf_cap, leaf_min};

impl<K: Ord, V> BPlusTreeMap<K, V> {
    /// Asserts that all B+ tree invariants hold. Panics with a diagnostic message if any
    /// invariant is violated.
    pub fn check_invariants(&self) {
        if self.storage.is_empty() {
            assert!(
                self.storage.root().is_none(),
                "empty map must have root = None"
            );
            assert!(
                self.storage.first_leaf().is_none(),
                "empty map must have first_leaf = None"
            );
            assert!(
                self.storage.last_leaf().is_none(),
                "empty map must have last_leaf = None"
            );
            assert_eq!(self.storage.height(), 0, "empty map must have height = 0");
            return;
        }

        let root = self
            .storage
            .root()
            .expect("non-empty map must have root = Some");
        let first_leaf = self
            .storage
            .first_leaf()
            .expect("non-empty map must have first_leaf = Some");
        let last_leaf = self
            .storage
            .last_leaf()
            .expect("non-empty map must have last_leaf = Some");

        let mut dfs_leaves: Vec<LeafRef<'_, K, V>> = Vec::new();
        let mut total_len = 0usize;

        check_node(
            root,
            self.storage.height(),
            None,
            None,
            None,
            &mut dfs_leaves,
            &mut total_len,
        );

        assert_eq!(
            total_len,
            self.storage.len(),
            "map.len ({}) != sum of leaf lengths ({})",
            self.storage.len(),
            total_len
        );
        assert!(
            !dfs_leaves.is_empty(),
            "non-empty map must have at least one leaf"
        );
        assert_eq!(
            dfs_leaves[0].id(),
            first_leaf.id(),
            "first_leaf does not match leftmost DFS leaf"
        );
        assert_eq!(
            dfs_leaves.last().unwrap().id(),
            last_leaf.id(),
            "last_leaf does not match rightmost DFS leaf"
        );

        // Verify doubly-linked leaf chain matches DFS leaf order in both directions,
        // and verify global strict ascending key order across adjacent leaves.
        for (i, &leaf) in dfs_leaves.iter().enumerate() {
            let expected_prev = if i == 0 {
                None
            } else {
                Some(dfs_leaves[i - 1].id())
            };
            let expected_next = if i + 1 == dfs_leaves.len() {
                None
            } else {
                Some(dfs_leaves[i + 1].id())
            };
            assert_eq!(leaf.prev_id(), expected_prev, "leaf {i} prev pointer mismatch");
            assert_eq!(leaf.next_id(), expected_next, "leaf {i} next pointer mismatch");

            if i > 0 {
                let prev_leaf = dfs_leaves[i - 1];
                assert!(
                    prev_leaf.keys().last().unwrap() < leaf.keys().first().unwrap(),
                    "keys not strictly increasing across leaf boundary {i}"
                );
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_node<'a, K: Ord, V>(
    node: NodeRef<'a, K, V>,
    expected_height: usize,
    expected_parent: Option<NodeId>,
    lower_bound: Option<&'a K>,
    upper_bound: Option<&'a K>,
    dfs_leaves: &mut Vec<LeafRef<'a, K, V>>,
    total_len: &mut usize,
) {
    let is_root = expected_parent.is_none();
    match node {
        NodeRef::Leaf(leaf) => {
            assert_eq!(expected_height, 0, "LeafNode found at non-zero height");
            assert_eq!(leaf.parent_id(), expected_parent, "LeafNode parent mismatch");

            let len = leaf.len();
            let lcap = leaf_cap::<K, V>();
            let lmin = leaf_min::<K, V>();
            assert!(len <= lcap, "LeafNode overflow: {len} > {lcap}");
            if is_root {
                assert!(len >= 1, "root LeafNode must have >= 1 entry");
            } else {
                assert!(len >= lmin, "non-root LeafNode underflow: {len} < {lmin}");
            }

            let keys = leaf.keys();
            for w in keys.windows(2) {
                assert!(w[0] < w[1], "LeafNode keys not strictly sorted");
            }
            if let Some(lo) = lower_bound {
                assert!(
                    keys[0] >= *lo,
                    "LeafNode key violates lower fence bound (expected >= sep)"
                );
            }
            if let Some(hi) = upper_bound {
                assert!(
                    *keys.last().unwrap() < *hi,
                    "LeafNode key violates upper fence bound (expected < sep)"
                );
            }

            dfs_leaves.push(leaf);
            *total_len += len;
        }
        NodeRef::Branch(branch) => {
            assert!(expected_height >= 1, "BranchNode found at expected height 0");
            assert_eq!(
                branch.height(),
                expected_height,
                "BranchNode height field mismatch"
            );
            assert_eq!(
                branch.parent_id(),
                expected_parent,
                "BranchNode parent mismatch"
            );

            let len = branch.len();
            let bcap = branch_cap::<K>();
            let bmin = branch_min::<K>();
            assert!(len <= bcap, "BranchNode overflow: {len} > {bcap}");
            if is_root {
                assert!(len >= 1, "root BranchNode must have >= 1 separator key");
            } else {
                assert!(len >= bmin, "non-root BranchNode underflow: {len} < {bmin}");
            }

            let keys = branch.keys();
            for w in keys.windows(2) {
                assert!(w[0] < w[1], "BranchNode separator keys not strictly sorted");
            }
            if let Some(lo) = lower_bound {
                assert!(
                    keys[0] >= *lo,
                    "BranchNode separator violates lower fence bound"
                );
            }
            if let Some(hi) = upper_bound {
                assert!(
                    *keys.last().unwrap() < *hi,
                    "BranchNode separator violates upper fence bound"
                );
            }

            let my_id = branch.id();
            for i in 0..=len {
                let child = branch.child_at(i);
                let child_lo = if i == 0 { lower_bound } else { Some(&keys[i - 1]) };
                let child_hi = if i == len { upper_bound } else { Some(&keys[i]) };
                check_node(
                    child,
                    expected_height - 1,
                    Some(my_id),
                    child_lo,
                    child_hi,
                    dfs_leaves,
                    total_len,
                );
            }
        }
    }
}
