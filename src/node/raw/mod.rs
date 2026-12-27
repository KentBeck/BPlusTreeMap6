//! Low-level `unsafe` node memory engine with compile-time adaptive byte-budgeted layouts.
//!
//! `LeafNode` and `BranchNode` capacities are computed at compile time from `size_of::<K>()`
//! and `size_of::<V>()` via `const fn`, giving zero runtime layout-carving overhead and zero
//! extra fields in `BPlusTreeMap<K, V>`.
//!
//! Each node is a single heap allocation whose raw `NonNull<u8>` base pointer retains full
//! provenance over its three disjoint regions:
//! - `LeafNode`: `[LeafHeader | keys: [K; CAPACITY] | values: [V; CAPACITY]]`
//! - `BranchNode`: `[BranchHeader | keys: [K; CAPACITY] | children: [ErasedPointer; CAPACITY + 1]]`

mod branch;
mod leaf;

use alloc::alloc::{Layout, dealloc};
use core::marker::PhantomData;
use core::mem::{align_of, size_of};
use core::ptr::{self, NonNull};

pub(crate) use branch::BranchNode;
pub(crate) use leaf::LeafNode;

pub(crate) type ErasedPointer = NonNull<u8>;

#[inline]
const fn align_up(offset: usize, alignment: usize) -> usize {
    (offset + alignment - 1) & !(alignment - 1)
}

#[inline]
const fn maximum_usize(first: usize, second: usize) -> usize {
    if first > second { first } else { second }
}

#[cfg(not(feature = "small-nodes"))]
#[inline]
const fn clamp_even_capacity(
    raw: usize,
    minimum_capacity: usize,
    maximum_capacity: usize,
) -> usize {
    let clamped = if raw < minimum_capacity {
        minimum_capacity
    } else if raw > maximum_capacity {
        maximum_capacity
    } else {
        raw
    };
    let even = clamped & !1;
    if even < minimum_capacity {
        minimum_capacity
    } else {
        even
    }
}

/// Compile-time adaptive `LeafNode` capacity for `(K, V)` (always even and `>= 4`).
///
/// Targets ~256 bytes of keys per leaf (keeping Structure-of-Arrays key search cache-hot even
/// for large `V`), while capping total leaf payload at 8 KiB so huge types stay compact.
#[cfg_attr(feature = "small-nodes", allow(clippy::extra_unused_type_parameters))]
pub(crate) const fn leaf_capacity<K, V>() -> usize {
    #[cfg(feature = "small-nodes")]
    {
        4
    }
    #[cfg(not(feature = "small-nodes"))]
    {
        const TARGET_KEY_BYTES: usize = 256;
        const MAXIMUM_LEAF_PAYLOAD_BYTES: usize = 8 * 1024;
        const MAXIMUM_CAPACITY: usize = 32;
        const MINIMUM_CAPACITY: usize = 4;

        let key_size = size_of::<K>();
        let by_key = if key_size == 0 {
            MAXIMUM_CAPACITY
        } else {
            TARGET_KEY_BYTES / key_size
        };

        let slot_size = key_size.saturating_add(size_of::<V>());
        let by_payload = if slot_size == 0 {
            MAXIMUM_CAPACITY
        } else {
            MAXIMUM_LEAF_PAYLOAD_BYTES / slot_size
        };

        let raw = if by_key < by_payload {
            by_key
        } else {
            by_payload
        };
        clamp_even_capacity(raw, MINIMUM_CAPACITY, MAXIMUM_CAPACITY)
    }
}

/// Minimum occupancy of a non-root `LeafNode` for `(K, V)`.
#[inline]
pub(crate) const fn leaf_minimum<K, V>() -> usize {
    leaf_capacity::<K, V>() / 2
}

/// Compile-time adaptive `BranchNode` separator capacity for `K` (always even and `>= 4`).
///
/// Targets 4 KiB of `(K, child_pointer)` payload per `BranchNode` (e.g., 256 for `u64`, 128 for `String`).
#[cfg_attr(feature = "small-nodes", allow(clippy::extra_unused_type_parameters))]
pub(crate) const fn branch_capacity<K>() -> usize {
    #[cfg(feature = "small-nodes")]
    {
        4
    }
    #[cfg(not(feature = "small-nodes"))]
    {
        const TARGET_BRANCH_BYTES: usize = 4 * 1024;
        const MAXIMUM_CAPACITY: usize = 256;
        const MINIMUM_CAPACITY: usize = 4;

        let slot_size = size_of::<K>().saturating_add(size_of::<ErasedPointer>());
        clamp_even_capacity(
            TARGET_BRANCH_BYTES / slot_size,
            MINIMUM_CAPACITY,
            MAXIMUM_CAPACITY,
        )
    }
}

/// Minimum separator occupancy of a non-root `BranchNode` for `K`.
#[inline]
pub(crate) const fn branch_minimum<K>() -> usize {
    branch_capacity::<K>() / 2
}

macro_rules! define_node_pointer {
    ($(#[$meta:meta])* $name:ident) => {
        $(#[$meta])*
        pub(crate) struct $name<K, V>(NonNull<u8>, PhantomData<(K, V)>);

        impl<K, V> Clone for $name<K, V> {
            #[inline]
            fn clone(&self) -> Self {
                *self
            }
        }

        impl<K, V> Copy for $name<K, V> {}

        impl<K, V> PartialEq for $name<K, V> {
            #[inline]
            fn eq(&self, other: &Self) -> bool {
                self.0 == other.0
            }
        }

        impl<K, V> Eq for $name<K, V> {}

        impl<K, V> core::fmt::Debug for $name<K, V> {
            fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                formatter.debug_tuple(stringify!($name)).field(&self.0).finish()
            }
        }

        impl<K, V> $name<K, V> {
            #[inline]
            pub(crate) fn from_erased(raw: ErasedPointer) -> Self {
                Self(raw, PhantomData)
            }

            #[inline]
            pub(crate) fn to_erased(self) -> ErasedPointer {
                self.0
            }

            #[inline]
            pub(super) fn base(self) -> *mut u8 {
                self.0.as_ptr()
            }
        }
    };
}

define_node_pointer!(
    /// Covariant, provenance-preserving pointer to a `LeafNode` heap block.
    LeafPointer
);

impl<K, V> LeafPointer<K, V> {
    #[inline]
    pub(crate) fn address(self) -> usize {
        self.0.as_ptr() as usize
    }

    #[inline]
    pub(crate) fn header_pointer(self) -> *mut LeafHeader<K, V> {
        self.base().cast::<LeafHeader<K, V>>()
    }

    #[inline]
    pub(crate) fn keys_pointer(self) -> *mut K {
        // SAFETY: `KEYS_OFFSET` is within the `LeafLayout::LAYOUT` allocation and aligned for `K`.
        unsafe { self.base().add(LeafLayout::<K, V>::KEYS_OFFSET).cast::<K>() }
    }

    #[inline]
    pub(crate) fn values_pointer(self) -> *mut V {
        // SAFETY: `VALUES_OFFSET` is within the `LeafLayout::LAYOUT` allocation and aligned for `V`.
        unsafe {
            self.base()
                .add(LeafLayout::<K, V>::VALUES_OFFSET)
                .cast::<V>()
        }
    }
}

define_node_pointer!(
    /// Covariant, provenance-preserving pointer to a `BranchNode` heap block.
    BranchPointer
);

impl<K, V> BranchPointer<K, V> {
    #[inline]
    pub(crate) fn header_pointer(self) -> *mut BranchHeader {
        self.base().cast::<BranchHeader>()
    }

    #[inline]
    pub(crate) fn keys_pointer(self) -> *mut K {
        // SAFETY: `KEYS_OFFSET` is within the `BranchLayout::LAYOUT` allocation and aligned for `K`.
        unsafe {
            self.base()
                .add(BranchLayout::<K, V>::KEYS_OFFSET)
                .cast::<K>()
        }
    }

    #[inline]
    pub(crate) fn children_pointer(self) -> *mut ErasedPointer {
        // SAFETY: `CHILDREN_OFFSET` is within the `BranchLayout::LAYOUT` allocation and aligned for `ErasedPointer`.
        unsafe {
            self.base()
                .add(BranchLayout::<K, V>::CHILDREN_OFFSET)
                .cast::<ErasedPointer>()
        }
    }
}

/// Typed pointer to either a `LeafNode` or a `BranchNode`.
pub(crate) enum NodePointer<K, V> {
    Leaf(LeafPointer<K, V>),
    Branch(BranchPointer<K, V>),
}

impl<K, V> Clone for NodePointer<K, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for NodePointer<K, V> {}

impl<K, V> PartialEq for NodePointer<K, V> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.to_erased() == other.to_erased()
    }
}

impl<K, V> Eq for NodePointer<K, V> {}

/// Header placed at byte offset 0 of every `LeafNode` allocation.
#[repr(C)]
pub(crate) struct LeafHeader<K, V> {
    pub(crate) length: u16,
    pub(crate) previous: Option<LeafPointer<K, V>>,
    pub(crate) next: Option<LeafPointer<K, V>>,
}

/// Header placed at byte offset 0 of every `BranchNode` allocation.
#[repr(C)]
pub(crate) struct BranchHeader {
    pub(crate) length: u16,
    pub(crate) height: u16,
}

/// Compile-time layout constants for a `LeafNode` block of `(K, V)`.
pub(super) struct LeafLayout<K, V>(PhantomData<(K, V)>);

impl<K, V> LeafLayout<K, V> {
    pub(super) const CAPACITY: usize = leaf_capacity::<K, V>();
    pub(super) const KEYS_OFFSET: usize = align_up(size_of::<LeafHeader<K, V>>(), align_of::<K>());
    pub(super) const VALUES_OFFSET: usize = align_up(
        Self::KEYS_OFFSET + Self::CAPACITY * size_of::<K>(),
        align_of::<V>(),
    );
    const ALIGNMENT: usize = maximum_usize(
        align_of::<LeafHeader<K, V>>(),
        maximum_usize(align_of::<K>(), align_of::<V>()),
    );
    const SIZE: usize = align_up(
        Self::VALUES_OFFSET + Self::CAPACITY * size_of::<V>(),
        Self::ALIGNMENT,
    );
    pub(super) const LAYOUT: Layout = match Layout::from_size_align(Self::SIZE, Self::ALIGNMENT) {
        Ok(layout) => layout,
        Err(_) => panic!("LeafNode layout overflow"),
    };
}

/// Compile-time layout constants for a `BranchNode` block of `(K, V)`.
pub(super) struct BranchLayout<K, V>(PhantomData<(K, V)>);

impl<K, V> BranchLayout<K, V> {
    pub(super) const CAPACITY: usize = branch_capacity::<K>();
    pub(super) const KEYS_OFFSET: usize = align_up(size_of::<BranchHeader>(), align_of::<K>());
    pub(super) const CHILDREN_OFFSET: usize = align_up(
        Self::KEYS_OFFSET + Self::CAPACITY * size_of::<K>(),
        align_of::<ErasedPointer>(),
    );
    const ALIGNMENT: usize = maximum_usize(
        align_of::<BranchHeader>(),
        maximum_usize(align_of::<K>(), align_of::<ErasedPointer>()),
    );
    const SIZE: usize = align_up(
        Self::CHILDREN_OFFSET + (Self::CAPACITY + 1) * size_of::<ErasedPointer>(),
        Self::ALIGNMENT,
    );
    pub(super) const LAYOUT: Layout = match Layout::from_size_align(Self::SIZE, Self::ALIGNMENT) {
        Ok(layout) => layout,
        Err(_) => panic!("BranchNode layout overflow"),
    };
}

/// Helper guard ensuring values are dropped even if dropping keys panics.
pub(super) struct SliceDropGuard<T>(pub(super) *mut [T]);

impl<T> Drop for SliceDropGuard<T> {
    fn drop(&mut self) {
        // SAFETY: Caller passes a valid pointer to initialized elements that must be dropped once.
        unsafe {
            ptr::drop_in_place(self.0);
        }
    }
}

/// Helper guard ensuring a node heap block is deallocated even if dropping its elements panics.
pub(super) struct BlockDeallocateGuard(pub(super) *mut u8, pub(super) Layout);

impl Drop for BlockDeallocateGuard {
    fn drop(&mut self) {
        // SAFETY: Caller passes a uniquely owned block allocated with `self.1`.
        unsafe {
            dealloc(self.0, self.1);
        }
    }
}

/// Drops a uniquely owned `BranchNode` (separator keys + block) on scope exit.
struct BranchDeallocateGuard<K, V>(BranchPointer<K, V>);

impl<K, V> Drop for BranchDeallocateGuard<K, V> {
    fn drop(&mut self) {
        // SAFETY: Caller transferred unique ownership of `self.0`.
        unsafe {
            BranchNode::deallocate(self.0);
        }
    }
}

/// Drains `branch.children[next..end]` via `drop_child`, resuming through unwind if one panics.
struct ChildRangeDrop<K, V> {
    branch: BranchPointer<K, V>,
    next: usize,
    end: usize,
    drop_child: unsafe fn(NodePointer<K, V>),
}

impl<K, V> ChildRangeDrop<K, V> {
    fn drain(&mut self) {
        while self.next < self.end {
            let child_index = self.next;
            self.next += 1;
            // SAFETY: Caller guarantees `branch` and `children[next..end]` are uniquely owned.
            unsafe {
                (self.drop_child)(BranchNode::child_at(self.branch, child_index));
            }
        }
    }
}

impl<K, V> Drop for ChildRangeDrop<K, V> {
    fn drop(&mut self) {
        self.drain();
    }
}

impl<K, V> NodePointer<K, V> {
    #[inline]
    pub(crate) fn to_erased(self) -> ErasedPointer {
        match self {
            NodePointer::Leaf(pointer) => pointer.to_erased(),
            NodePointer::Branch(pointer) => pointer.to_erased(),
        }
    }

    #[inline]
    pub(crate) fn unwrap_leaf(self) -> LeafPointer<K, V> {
        match self {
            NodePointer::Leaf(pointer) => pointer,
            NodePointer::Branch(_) => unreachable!("expected LeafNode child"),
        }
    }

    #[inline]
    pub(crate) fn unwrap_branch(self) -> BranchPointer<K, V> {
        match self {
            NodePointer::Branch(pointer) => pointer,
            NodePointer::Leaf(_) => unreachable!("expected BranchNode child"),
        }
    }

    /// Recursively drops and deallocates the entire subtree rooted at `self` (panic-safe).
    ///
    /// # Safety
    /// `self` must be the unique owning root of a valid subtree whose nodes are not aliased.
    pub(crate) unsafe fn drop_subtree(self) {
        match self {
            // SAFETY: `leaf` is uniquely owned.
            NodePointer::Leaf(leaf) => unsafe { LeafNode::deallocate(leaf) },
            NodePointer::Branch(branch) => {
                // Declared first so it drops LAST — after `children` finishes draining.
                let _free_branch = BranchDeallocateGuard(branch);
                // SAFETY: `branch` is valid and uniquely owned.
                let end = unsafe { BranchNode::length(branch) + 1 };
                let mut children = ChildRangeDrop {
                    branch,
                    next: 0,
                    end,
                    drop_child: Self::drop_subtree,
                };
                children.drain();
            }
        }
    }

    /// Recursively drops and deallocates only the `BranchNode`s in the subtree rooted at `self`,
    /// leaving all `LeafNode`s completely untouched. Used by `IntoIter`.
    ///
    /// # Safety
    /// `self` must be the unique owning root of a valid subtree whose `BranchNode`s are not aliased.
    pub(crate) unsafe fn free_branches_only(self) {
        let NodePointer::Branch(branch) = self else {
            return;
        };
        // Declared first so it drops LAST — after `children` finishes draining.
        let _free_branch = BranchDeallocateGuard(branch);
        // SAFETY: `branch` is valid and uniquely owned.
        if unsafe { BranchNode::height(branch) } > 1 {
            // SAFETY: `branch` is valid and uniquely owned.
            let end = unsafe { BranchNode::length(branch) + 1 };
            let mut children = ChildRangeDrop {
                branch,
                next: 0,
                end,
                drop_child: Self::free_branches_only,
            };
            children.drain();
        }
    }
}
