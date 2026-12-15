//! A B+ tree implementation designed as a plug-compatible replacement for
//! [`std::collections::BTreeMap`].

#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]

extern crate alloc;

#[cfg(feature = "std")]
extern crate std;

// All `unsafe` code in this crate is strictly localized inside `node`.
// Every other module is compiler-enforced `#[forbid(unsafe_code)]`.
mod node;

#[forbid(unsafe_code)]
mod entry;
#[forbid(unsafe_code)]
mod insert;
#[forbid(unsafe_code)]
mod invariants;
#[forbid(unsafe_code)]
mod iter;
#[forbid(unsafe_code)]
mod map;
#[forbid(unsafe_code)]
mod ops;
#[forbid(unsafe_code)]
mod range;
#[forbid(unsafe_code)]
mod remove;
#[forbid(unsafe_code)]
mod search;

pub use map::BPlusTreeMap;
#[cfg(feature = "delete_profile")]
pub use remove::DeleteProfile;

/// Convenience drop-in alias for [`std::collections::BTreeMap`].
pub type BTreeMap<K, V> = BPlusTreeMap<K, V>;

/// Mirror of [`std::collections::btree_map`] exporting iterator and entry types.
pub mod bplus_tree_map {
    pub use crate::entry::{Entry, OccupiedEntry, VacantEntry};
    pub use crate::iter::{
        IntoIter, IntoKeys, IntoValues, Iter, IterMut, Keys, Values, ValuesMut,
    };
    pub use crate::ops::ExtractIf;
    pub use crate::range::{Range, RangeMut};
}

/// Convenience alias mirroring [`std::collections::btree_map`].
pub use bplus_tree_map as btree_map;
