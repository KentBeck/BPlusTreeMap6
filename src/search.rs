//! Intra-node key search and safe tree descent helpers.

use core::borrow::Borrow;
use core::cmp::Ordering;

use crate::node::{ChildPath, LeafRef, NodeRef, TreeStorage};

/// Searches a sorted `LeafNode` key slice for `target` using `Ord::cmp`.
#[inline]
pub(crate) fn search_leaf_keys<K, Q>(keys: &[K], target: &Q) -> Result<usize, usize>
where
    K: Borrow<Q> + Ord,
    Q: Ord + ?Sized,
{
    let idx = keys.partition_point(|k| k.borrow().cmp(target) == Ordering::Less);
    if idx < keys.len() && keys[idx].borrow().cmp(target) == Ordering::Equal {
        Ok(idx)
    } else {
        Err(idx)
    }
}

/// Returns the child index in a `BranchNode` whose subtree may contain `target`.
///
/// Recall the fence invariant: `children[i]` holds keys `< keys[i]`, while
/// `children[i + 1]` holds keys `>= keys[i]`.
#[inline]
pub(crate) fn search_branch_child<K, Q>(keys: &[K], target: &Q) -> usize
where
    K: Borrow<Q> + Ord,
    Q: Ord + ?Sized,
{
    keys.partition_point(|k| k.borrow().cmp(target) != Ordering::Greater)
}

/// Descends from `root` to the `LeafNode` that contains (or would contain) `key`.
#[inline]
pub(crate) fn find_leaf_in<'a, K, V, Q>(
    storage: &'a TreeStorage<K, V>,
    key: &Q,
) -> Option<LeafRef<'a, K, V>>
where
    K: Borrow<Q> + Ord,
    Q: Ord + ?Sized,
{
    let mut node = storage.root()?;
    loop {
        match node {
            NodeRef::Leaf(leaf) => return Some(leaf),
            NodeRef::Branch(branch) => {
                let child_idx = search_branch_child(branch.keys(), key);
                node = branch.child_at(child_idx);
            }
        }
    }
}

/// Locates the `LeafNode` for `key` and searches its keys.
#[inline]
pub(crate) fn search_leaf_in<'a, K, V, Q>(
    storage: &'a TreeStorage<K, V>,
    key: &Q,
) -> Option<(LeafRef<'a, K, V>, Result<usize, usize>)>
where
    K: Borrow<Q> + Ord,
    Q: Ord + ?Sized,
{
    let leaf = find_leaf_in(storage, key)?;
    let res = search_leaf_keys(leaf.keys(), key);
    Some((leaf, res))
}

pub(crate) type SearchWithPath = (Result<usize, usize>, ChildPath);

/// Descends from `root` to the `LeafNode` for `key`, recording the branch child index at each
/// level in a stack-allocated `ChildPath`, and searches the leaf's keys.
#[inline]
pub(crate) fn search_leaf_with_path<'a, K, V, Q>(
    storage: &'a TreeStorage<K, V>,
    key: &Q,
) -> Option<(LeafRef<'a, K, V>, SearchWithPath)>
where
    K: Borrow<Q> + Ord,
    Q: Ord + ?Sized,
{
    let mut node = storage.root()?;
    let mut path = ChildPath::new();
    loop {
        match node {
            NodeRef::Leaf(leaf) => {
                let res = search_leaf_keys(leaf.keys(), key);
                return Some((leaf, (res, path)));
            }
            NodeRef::Branch(branch) => {
                let child_idx = search_branch_child(branch.keys(), key);
                path.push(child_idx);
                node = branch.child_at(child_idx);
            }
        }
    }
}
