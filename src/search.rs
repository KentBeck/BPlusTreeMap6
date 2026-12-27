//! Intra-node key search and safe tree descent helpers.

use core::borrow::Borrow;
use core::cmp::Ordering;

use crate::node::{LeafReference, TreeStorage};

/// Searches a sorted `LeafNode` key slice for `target` using `Ord::cmp`.
#[inline]
pub(crate) fn search_leaf_keys<K, Q>(keys: &[K], target: &Q) -> Result<usize, usize>
where
    K: Borrow<Q> + Ord,
    Q: Ord + ?Sized,
{
    let index = keys.partition_point(|key| key.borrow().cmp(target) == Ordering::Less);
    if index < keys.len() && keys[index].borrow().cmp(target) == Ordering::Equal {
        Ok(index)
    } else {
        Err(index)
    }
}

/// Returns the child index in a `BranchNode` whose subtree may contain `target`.
///
/// Recall the fence invariant: `children[index]` holds keys `< keys[index]`, while
/// `children[index + 1]` holds keys `>= keys[index]`.
#[inline]
pub(crate) fn search_branch_child<K, Q>(keys: &[K], target: &Q) -> usize
where
    K: Borrow<Q> + Ord,
    Q: Ord + ?Sized,
{
    keys.partition_point(|key| key.borrow().cmp(target) != Ordering::Greater)
}

/// Descends from `root` to the `LeafNode` that contains (or would contain) `key`.
#[inline]
pub(crate) fn find_leaf_in<'a, K, V, Q>(
    storage: &'a TreeStorage<K, V>,
    key: &Q,
) -> Option<LeafReference<'a, K, V>>
where
    K: Borrow<Q> + Ord,
    Q: Ord + ?Sized,
{
    storage.descend_to_leaf(|keys| search_branch_child(keys, key))
}

/// Locates the `LeafNode` for `key` and searches its keys.
#[inline]
pub(crate) fn search_leaf_in<'a, K, V, Q>(
    storage: &'a TreeStorage<K, V>,
    key: &Q,
) -> Option<(LeafReference<'a, K, V>, Result<usize, usize>)>
where
    K: Borrow<Q> + Ord,
    Q: Ord + ?Sized,
{
    let leaf = find_leaf_in(storage, key)?;
    Some((leaf, search_leaf_keys(leaf.keys(), key)))
}
