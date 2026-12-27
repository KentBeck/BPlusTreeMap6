//! Safe full structural, ordering, fence-key, and pointer-graph invariant checker.

use alloc::vec::Vec;

use crate::map::BPlusTreeMap;
use crate::node::{
    LeafReference, NodeReference, branch_capacity, branch_minimum, leaf_capacity, leaf_minimum,
};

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

        let mut visited_leaves: Vec<LeafReference<'_, K, V>> = Vec::new();
        let mut total_length = 0usize;

        check_node(
            root,
            self.storage.height(),
            true,
            None,
            None,
            &mut visited_leaves,
            &mut total_length,
        );

        assert_eq!(
            total_length,
            self.storage.length(),
            "map.length ({}) != sum of leaf lengths ({})",
            self.storage.length(),
            total_length
        );
        assert!(
            !visited_leaves.is_empty(),
            "non-empty map must have at least one leaf"
        );
        assert_eq!(
            visited_leaves[0].identity(),
            first_leaf.identity(),
            "first_leaf does not match leftmost visited leaf"
        );
        assert_eq!(
            visited_leaves.last().unwrap().identity(),
            last_leaf.identity(),
            "last_leaf does not match rightmost visited leaf"
        );

        // Verify doubly-linked leaf chain matches depth-first leaf order in both directions,
        // and verify global strict ascending key order across adjacent leaves.
        for (index, &leaf) in visited_leaves.iter().enumerate() {
            let expected_previous = if index == 0 {
                None
            } else {
                Some(visited_leaves[index - 1].identity())
            };
            let expected_next = if index + 1 == visited_leaves.len() {
                None
            } else {
                Some(visited_leaves[index + 1].identity())
            };
            assert_eq!(
                leaf.previous_identity(),
                expected_previous,
                "leaf {index} previous pointer mismatch"
            );
            assert_eq!(
                leaf.next_identity(),
                expected_next,
                "leaf {index} next pointer mismatch"
            );

            if index > 0 {
                let previous_leaf = visited_leaves[index - 1];
                assert!(
                    previous_leaf.keys().last().unwrap() < leaf.keys().first().unwrap(),
                    "keys not strictly increasing across leaf boundary {index}"
                );
            }
        }
    }
}

fn check_keys_and_bounds<K: Ord>(
    kind: &str,
    keys: &[K],
    capacity: usize,
    minimum: usize,
    is_root: bool,
    lower_bound: Option<&K>,
    upper_bound: Option<&K>,
) {
    let length = keys.len();
    assert!(length <= capacity, "{kind} overflow: {length} > {capacity}");
    if is_root {
        assert!(length >= 1, "root {kind} must have >= 1 key");
    } else {
        assert!(
            length >= minimum,
            "non-root {kind} underflow: {length} < {minimum}"
        );
    }
    for pair in keys.windows(2) {
        assert!(pair[0] < pair[1], "{kind} keys not strictly sorted");
    }
    if let Some(lower) = lower_bound {
        assert!(
            keys[0] >= *lower,
            "{kind} key violates lower fence bound (expected >= separator)"
        );
    }
    if let Some(upper) = upper_bound {
        assert!(
            *keys.last().unwrap() < *upper,
            "{kind} key violates upper fence bound (expected < separator)"
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn check_node<'a, K: Ord, V>(
    node: NodeReference<'a, K, V>,
    expected_height: usize,
    is_root: bool,
    lower_bound: Option<&'a K>,
    upper_bound: Option<&'a K>,
    visited_leaves: &mut Vec<LeafReference<'a, K, V>>,
    total_length: &mut usize,
) {
    match node {
        NodeReference::Leaf(leaf) => {
            assert_eq!(expected_height, 0, "LeafNode found at non-zero height");

            let keys = leaf.keys();
            check_keys_and_bounds(
                "LeafNode",
                keys,
                leaf_capacity::<K, V>(),
                leaf_minimum::<K, V>(),
                is_root,
                lower_bound,
                upper_bound,
            );

            visited_leaves.push(leaf);
            *total_length += keys.len();
        }
        NodeReference::Branch(branch) => {
            assert!(
                expected_height >= 1,
                "BranchNode found at expected height 0"
            );
            assert_eq!(
                branch.height(),
                expected_height,
                "BranchNode height field mismatch"
            );

            let keys = branch.keys();
            check_keys_and_bounds(
                "BranchNode",
                keys,
                branch_capacity::<K>(),
                branch_minimum::<K>(),
                is_root,
                lower_bound,
                upper_bound,
            );

            let length = keys.len();
            for index in 0..=length {
                let child = branch.child_at(index);
                let child_lower = if index == 0 {
                    lower_bound
                } else {
                    Some(&keys[index - 1])
                };
                let child_upper = if index == length {
                    upper_bound
                } else {
                    Some(&keys[index])
                };
                check_node(
                    child,
                    expected_height - 1,
                    false,
                    child_lower,
                    child_upper,
                    visited_leaves,
                    total_length,
                );
            }
        }
    }
}
