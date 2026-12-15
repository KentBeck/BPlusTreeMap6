//! Low-level `unsafe` node memory engine with compile-time adaptive byte-budgeted layouts.
//!
//! `LeafNode` and `BranchNode` capacities are computed at compile time from `size_of::<K>()`
//! and `size_of::<V>()` via `const fn`, giving zero runtime layout-carving overhead and zero
//! extra fields in `BPlusTreeMap<K, V>`.
//!
//! Each node is a single heap allocation whose raw `NonNull<u8>` base pointer retains full
//! provenance over its three disjoint regions:
//! - `LeafNode`: `[LeafHeader | keys: [K; CAP] | vals: [V; CAP]]`
//! - `BranchNode`: `[BranchHeader | keys: [K; CAP] | children: [ErasedPtr; CAP + 1]]`

mod branch;
mod leaf;

use alloc::alloc::{Layout, dealloc};
use core::marker::PhantomData;
use core::mem::{align_of, size_of};
use core::ptr::{self, NonNull};

pub(crate) use branch::BranchNode;
pub(crate) use leaf::LeafNode;

pub(crate) type ErasedPtr = NonNull<u8>;

#[inline]
const fn align_up(offset: usize, align: usize) -> usize {
    (offset + align - 1) & !(align - 1)
}

#[inline]
const fn max_usize(a: usize, b: usize) -> usize {
    if a > b { a } else { b }
}

#[cfg(not(feature = "small-nodes"))]
#[inline]
const fn clamp_even_cap(raw: usize, min_cap: usize, max_cap: usize) -> usize {
    let clamped = if raw < min_cap {
        min_cap
    } else if raw > max_cap {
        max_cap
    } else {
        raw
    };
    let even = clamped & !1;
    if even < min_cap { min_cap } else { even }
}

/// Compile-time adaptive `LeafNode` capacity for `(K, V)` (always even and `>= 4`).
///
/// Targets ~256 bytes of keys per leaf (keeping SoA key search cache-hot even for large `V`),
/// while capping total leaf payload at 8 KiB so huge types stay compact.
#[cfg_attr(feature = "small-nodes", allow(clippy::extra_unused_type_parameters))]
pub(crate) const fn leaf_cap<K, V>() -> usize {
    #[cfg(feature = "small-nodes")]
    {
        4
    }
    #[cfg(not(feature = "small-nodes"))]
    {
        const TARGET_KEY_BYTES: usize = 256;
        const MAX_LEAF_PAYLOAD_BYTES: usize = 8 * 1024;
        const MAX_CAP: usize = 32;
        const MIN_CAP: usize = 4;

        let k_size = size_of::<K>();
        let by_key = if k_size == 0 {
            MAX_CAP
        } else {
            TARGET_KEY_BYTES / k_size
        };

        let slot_size = k_size.saturating_add(size_of::<V>());
        let by_payload = if slot_size == 0 {
            MAX_CAP
        } else {
            MAX_LEAF_PAYLOAD_BYTES / slot_size
        };

        let raw = if by_key < by_payload {
            by_key
        } else {
            by_payload
        };
        clamp_even_cap(raw, MIN_CAP, MAX_CAP)
    }
}

/// Minimum occupancy of a non-root `LeafNode` for `(K, V)`.
#[inline]
pub(crate) const fn leaf_min<K, V>() -> usize {
    leaf_cap::<K, V>() / 2
}

/// Compile-time adaptive `BranchNode` separator capacity for `K` (always even and `>= 4`).
///
/// Targets 4 KiB of `(K, child_ptr)` payload per `BranchNode` (e.g., 256 for `u64`, 128 for `String`).
#[cfg_attr(feature = "small-nodes", allow(clippy::extra_unused_type_parameters))]
pub(crate) const fn branch_cap<K>() -> usize {
    #[cfg(feature = "small-nodes")]
    {
        4
    }
    #[cfg(not(feature = "small-nodes"))]
    {
        const TARGET_BRANCH_BYTES: usize = 4 * 1024;
        const MAX_CAP: usize = 256;
        const MIN_CAP: usize = 4;

        let slot_size = size_of::<K>().saturating_add(size_of::<ErasedPtr>());
        clamp_even_cap(TARGET_BRANCH_BYTES / slot_size, MIN_CAP, MAX_CAP)
    }
}

/// Minimum separator occupancy of a non-root `BranchNode` for `K`.
#[inline]
pub(crate) const fn branch_min<K>() -> usize {
    branch_cap::<K>() / 2
}

macro_rules! define_node_ptr {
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
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                f.debug_tuple(stringify!($name)).field(&self.0).finish()
            }
        }

        impl<K, V> $name<K, V> {
            #[inline]
            pub(crate) fn from_erased(raw: ErasedPtr) -> Self {
                Self(raw, PhantomData)
            }

            #[inline]
            pub(crate) fn to_erased(self) -> ErasedPtr {
                self.0
            }

            #[inline]
            pub(crate) fn addr(self) -> usize {
                self.0.as_ptr() as usize
            }

            #[inline]
            pub(super) fn base(self) -> *mut u8 {
                self.0.as_ptr()
            }
        }
    };
}

define_node_ptr!(
    /// Covariant, provenance-preserving pointer to a `LeafNode` heap block.
    LeafPtr
);

impl<K, V> LeafPtr<K, V> {
    #[inline]
    pub(crate) fn hdr_ptr(self) -> *mut LeafHeader<K, V> {
        self.base().cast::<LeafHeader<K, V>>()
    }

    #[inline]
    pub(crate) fn keys_ptr(self) -> *mut K {
        // SAFETY: `KEYS_OFFSET` is within the `LeafSpec::LAYOUT` allocation and aligned for `K`.
        unsafe { self.base().add(LeafSpec::<K, V>::KEYS_OFFSET).cast::<K>() }
    }

    #[inline]
    pub(crate) fn vals_ptr(self) -> *mut V {
        // SAFETY: `VALS_OFFSET` is within the `LeafSpec::LAYOUT` allocation and aligned for `V`.
        unsafe { self.base().add(LeafSpec::<K, V>::VALS_OFFSET).cast::<V>() }
    }
}

define_node_ptr!(
    /// Covariant, provenance-preserving pointer to a `BranchNode` heap block.
    BranchPtr
);

impl<K, V> BranchPtr<K, V> {
    #[inline]
    pub(crate) fn hdr_ptr(self) -> *mut BranchHeader<K, V> {
        self.base().cast::<BranchHeader<K, V>>()
    }

    #[inline]
    pub(crate) fn keys_ptr(self) -> *mut K {
        // SAFETY: `KEYS_OFFSET` is within the `BranchSpec::LAYOUT` allocation and aligned for `K`.
        unsafe { self.base().add(BranchSpec::<K, V>::KEYS_OFFSET).cast::<K>() }
    }

    #[inline]
    pub(crate) fn children_ptr(self) -> *mut ErasedPtr {
        // SAFETY: `CHILDREN_OFFSET` is within the `BranchSpec::LAYOUT` allocation and aligned for `ErasedPtr`.
        unsafe {
            self.base()
                .add(BranchSpec::<K, V>::CHILDREN_OFFSET)
                .cast::<ErasedPtr>()
        }
    }
}

/// Typed pointer to either a `LeafNode` or a `BranchNode`.
pub(crate) enum NodePtr<K, V> {
    Leaf(LeafPtr<K, V>),
    Branch(BranchPtr<K, V>),
}

impl<K, V> Clone for NodePtr<K, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for NodePtr<K, V> {}

impl<K, V> PartialEq for NodePtr<K, V> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.to_erased() == other.to_erased()
    }
}

impl<K, V> Eq for NodePtr<K, V> {}

/// Header placed at byte offset 0 of every `LeafNode` allocation.
#[repr(C)]
pub(crate) struct LeafHeader<K, V> {
    pub(crate) len: u16,
    pub(crate) parent: Option<BranchPtr<K, V>>,
    pub(crate) prev: Option<LeafPtr<K, V>>,
    pub(crate) next: Option<LeafPtr<K, V>>,
}

/// Header placed at byte offset 0 of every `BranchNode` allocation.
#[repr(C)]
pub(crate) struct BranchHeader<K, V> {
    pub(crate) len: u16,
    pub(crate) height: u16,
    pub(crate) parent: Option<BranchPtr<K, V>>,
}

/// Compile-time layout constants for a `LeafNode` block of `(K, V)`.
pub(super) struct LeafSpec<K, V>(PhantomData<(K, V)>);

impl<K, V> LeafSpec<K, V> {
    pub(super) const CAP: usize = leaf_cap::<K, V>();
    pub(super) const KEYS_OFFSET: usize = align_up(size_of::<LeafHeader<K, V>>(), align_of::<K>());
    pub(super) const VALS_OFFSET: usize = align_up(
        Self::KEYS_OFFSET + Self::CAP * size_of::<K>(),
        align_of::<V>(),
    );
    const ALIGN: usize = max_usize(
        align_of::<LeafHeader<K, V>>(),
        max_usize(align_of::<K>(), align_of::<V>()),
    );
    const SIZE: usize = align_up(Self::VALS_OFFSET + Self::CAP * size_of::<V>(), Self::ALIGN);
    pub(super) const LAYOUT: Layout = match Layout::from_size_align(Self::SIZE, Self::ALIGN) {
        Ok(layout) => layout,
        Err(_) => panic!("LeafNode layout overflow"),
    };
}

/// Compile-time layout constants for a `BranchNode` block of `(K, V)`.
pub(super) struct BranchSpec<K, V>(PhantomData<(K, V)>);

impl<K, V> BranchSpec<K, V> {
    pub(super) const CAP: usize = branch_cap::<K>();
    pub(super) const KEYS_OFFSET: usize =
        align_up(size_of::<BranchHeader<K, V>>(), align_of::<K>());
    pub(super) const CHILDREN_OFFSET: usize = align_up(
        Self::KEYS_OFFSET + Self::CAP * size_of::<K>(),
        align_of::<ErasedPtr>(),
    );
    const ALIGN: usize = max_usize(
        align_of::<BranchHeader<K, V>>(),
        max_usize(align_of::<K>(), align_of::<ErasedPtr>()),
    );
    const SIZE: usize = align_up(
        Self::CHILDREN_OFFSET + (Self::CAP + 1) * size_of::<ErasedPtr>(),
        Self::ALIGN,
    );
    pub(super) const LAYOUT: Layout = match Layout::from_size_align(Self::SIZE, Self::ALIGN) {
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
pub(super) struct BlockDeallocGuard(pub(super) *mut u8, pub(super) Layout);

impl Drop for BlockDeallocGuard {
    fn drop(&mut self) {
        // SAFETY: Caller passes a uniquely owned block allocated with `self.1`.
        unsafe {
            dealloc(self.0, self.1);
        }
    }
}

impl<K, V> NodePtr<K, V> {
    #[inline]
    pub(crate) fn to_erased(self) -> ErasedPtr {
        match self {
            NodePtr::Leaf(p) => p.to_erased(),
            NodePtr::Branch(p) => p.to_erased(),
        }
    }

    #[inline]
    pub(crate) fn unwrap_leaf(self) -> LeafPtr<K, V> {
        match self {
            NodePtr::Leaf(p) => p,
            NodePtr::Branch(_) => unreachable!("expected LeafNode child"),
        }
    }

    #[inline]
    pub(crate) fn unwrap_branch(self) -> BranchPtr<K, V> {
        match self {
            NodePtr::Branch(p) => p,
            NodePtr::Leaf(_) => unreachable!("expected BranchNode child"),
        }
    }

    /// Sets `parent` on the pointed-to node.
    ///
    /// # Safety
    /// `self` must point to a valid, exclusively accessible node allocation.
    #[inline]
    pub(crate) unsafe fn set_parent(self, parent: Option<BranchPtr<K, V>>) {
        match self {
            NodePtr::Leaf(leaf) => {
                // SAFETY: Caller guarantees exclusive access to `leaf`.
                unsafe {
                    (*leaf.hdr_ptr()).parent = parent;
                }
            }
            NodePtr::Branch(branch) => {
                // SAFETY: Caller guarantees exclusive access to `branch`.
                unsafe {
                    (*branch.hdr_ptr()).parent = parent;
                }
            }
        }
    }

    /// Panic-safely drops and deallocates all `BranchNode`s (and `LeafNode`s when `DROP_LEAVES`)
    /// in the subtree rooted at `self`.
    ///
    /// # Safety
    /// `self` must be the unique owning root of a valid subtree whose nodes are not aliased.
    unsafe fn drop_nodes<const DROP_LEAVES: bool>(self) {
        match self {
            NodePtr::Leaf(leaf) => {
                if DROP_LEAVES {
                    // SAFETY: `leaf` is uniquely owned.
                    unsafe {
                        LeafNode::dealloc(leaf);
                    }
                }
            }
            NodePtr::Branch(branch) => {
                struct BranchDropGuard<K, V, const DROP_LEAVES: bool> {
                    branch: BranchPtr<K, V>,
                    next_child: usize,
                    num_children: usize,
                    height: u16,
                }
                impl<K, V, const DROP_LEAVES: bool> BranchDropGuard<K, V, DROP_LEAVES> {
                    fn drop_remaining(&mut self) {
                        while self.next_child < self.num_children {
                            let i = self.next_child;
                            self.next_child += 1;
                            // SAFETY: `i < num_children`, so `children[i]` is initialized.
                            let child = unsafe {
                                let raw = *self.branch.children_ptr().add(i);
                                if self.height == 1 {
                                    NodePtr::Leaf(LeafPtr::<K, V>::from_erased(raw))
                                } else {
                                    NodePtr::Branch(BranchPtr::<K, V>::from_erased(raw))
                                }
                            };
                            // SAFETY: Each child is uniquely owned by this subtree.
                            unsafe {
                                child.drop_nodes::<DROP_LEAVES>();
                            }
                        }
                    }
                }
                impl<K, V, const DROP_LEAVES: bool> Drop for BranchDropGuard<K, V, DROP_LEAVES> {
                    fn drop(&mut self) {
                        struct FinalBranchFree<K, V>(BranchPtr<K, V>);
                        impl<K, V> Drop for FinalBranchFree<K, V> {
                            fn drop(&mut self) {
                                // SAFETY: `self.0` is uniquely owned.
                                unsafe {
                                    BranchNode::dealloc(self.0);
                                }
                            }
                        }
                        let _free_branch = FinalBranchFree(self.branch);
                        self.drop_remaining();
                    }
                }

                // SAFETY: `branch` is valid and uniquely owned.
                let (num_children, height) = unsafe {
                    let h = &*branch.hdr_ptr();
                    (h.len as usize + 1, h.height)
                };
                let mut guard = BranchDropGuard::<K, V, DROP_LEAVES> {
                    branch,
                    next_child: 0,
                    num_children: if !DROP_LEAVES && height == 1 {
                        0
                    } else {
                        num_children
                    },
                    height,
                };
                guard.drop_remaining();
            }
        }
    }

    /// Recursively drops and deallocates the entire subtree rooted at `self` (panic-safe).
    ///
    /// # Safety
    /// `self` must be the unique owning root of a valid subtree whose nodes are not aliased.
    #[inline]
    pub(crate) unsafe fn drop_subtree(self) {
        // SAFETY: Same preconditions as `drop_nodes::<true>`.
        unsafe {
            self.drop_nodes::<true>();
        }
    }

    /// Recursively drops and deallocates only the `BranchNode`s in the subtree rooted at `self`,
    /// leaving all `LeafNode`s completely untouched. Used by `IntoIter`.
    ///
    /// # Safety
    /// `self` must be the unique owning root of a valid subtree whose `BranchNode`s are not aliased.
    #[inline]
    pub(crate) unsafe fn free_branches_only(self) {
        // SAFETY: Same preconditions as `drop_nodes::<false>`.
        unsafe {
            self.drop_nodes::<false>();
        }
    }

    /// Deep-clones the subtree rooted at `self` without requiring `K: Ord`, linking cloned
    /// `LeafNode`s in left-to-right order and updating `first_leaf` / `last_leaf` (panic-safe).
    ///
    /// # Safety
    /// `self` must be a valid root of a tree accessible for shared reads.
    pub(crate) unsafe fn clone_subtree(
        self,
        first_leaf: &mut Option<LeafPtr<K, V>>,
        last_leaf: &mut Option<LeafPtr<K, V>>,
    ) -> NodePtr<K, V>
    where
        K: Clone,
        V: Clone,
    {
        match self {
            NodePtr::Leaf(src_ptr) => {
                let dst_ptr = LeafNode::alloc::<K, V>();

                struct LeafAllocGuard<K, V>(Option<LeafPtr<K, V>>);
                impl<K, V> Drop for LeafAllocGuard<K, V> {
                    fn drop(&mut self) {
                        if let Some(p) = self.0.take() {
                            // SAFETY: Uniquely owned partial leaf.
                            unsafe {
                                LeafNode::dealloc(p);
                            }
                        }
                    }
                }

                let mut guard = LeafAllocGuard(Some(dst_ptr));
                // SAFETY: `src_ptr` is valid for shared reads.
                let len = unsafe { LeafNode::len(src_ptr) };
                for i in 0..len {
                    // SAFETY: `i < len`, `src_ptr` valid for shared reads.
                    let (k, v) = unsafe {
                        (
                            (*src_ptr.keys_ptr().add(i)).clone(),
                            (*src_ptr.vals_ptr().add(i)).clone(),
                        )
                    };
                    // SAFETY: `dst_ptr` is uniquely owned and `i < LeafSpec::CAP`.
                    unsafe {
                        dst_ptr.keys_ptr().add(i).write(k);
                        dst_ptr.vals_ptr().add(i).write(v);
                        (*dst_ptr.hdr_ptr()).len = (i + 1) as u16;
                    }
                }

                let dst_ptr = guard.0.take().unwrap();
                if let Some(prev_ptr) = *last_leaf {
                    // SAFETY: `prev_ptr` and `dst_ptr` are distinct newly-cloned leaves.
                    unsafe {
                        (*prev_ptr.hdr_ptr()).next = Some(dst_ptr);
                        (*dst_ptr.hdr_ptr()).prev = Some(prev_ptr);
                    }
                } else {
                    *first_leaf = Some(dst_ptr);
                }
                *last_leaf = Some(dst_ptr);

                NodePtr::Leaf(dst_ptr)
            }
            NodePtr::Branch(src_ptr) => {
                // SAFETY: `src_ptr` is valid for shared reads.
                let (len, height) = unsafe {
                    let h = &*src_ptr.hdr_ptr();
                    (h.len as usize, h.height)
                };
                let dst_ptr = BranchNode::alloc::<K, V>(height);

                struct BranchCloneGuard<K, V> {
                    branch: Option<BranchPtr<K, V>>,
                    cloned_children: usize,
                    height: u16,
                }
                impl<K, V> Drop for BranchCloneGuard<K, V> {
                    fn drop(&mut self) {
                        if let Some(b_ptr) = self.branch.take() {
                            for i in 0..self.cloned_children {
                                // SAFETY: `0..cloned_children` are initialized uniquely owned subtrees.
                                let child = unsafe {
                                    let raw = *b_ptr.children_ptr().add(i);
                                    if self.height == 1 {
                                        NodePtr::Leaf(LeafPtr::<K, V>::from_erased(raw))
                                    } else {
                                        NodePtr::Branch(BranchPtr::<K, V>::from_erased(raw))
                                    }
                                };
                                // SAFETY: Each child is uniquely owned.
                                unsafe {
                                    child.drop_subtree();
                                }
                            }
                            // SAFETY: `b_ptr` is uniquely owned; `dealloc` frees its cloned keys.
                            unsafe {
                                BranchNode::dealloc(b_ptr);
                            }
                        }
                    }
                }

                let mut guard = BranchCloneGuard {
                    branch: Some(dst_ptr),
                    cloned_children: 0,
                    height,
                };

                // Clone separator keys first.
                for i in 0..len {
                    // SAFETY: `i < len`, `src_ptr` valid for shared reads.
                    let kc = unsafe { (*src_ptr.keys_ptr().add(i)).clone() };
                    // SAFETY: `dst_ptr` is uniquely owned and `i < BranchSpec::CAP`.
                    unsafe {
                        dst_ptr.keys_ptr().add(i).write(kc);
                        (*dst_ptr.hdr_ptr()).len = (i + 1) as u16;
                    }
                }

                // Clone children left-to-right so leaf links are established in sorted order.
                for i in 0..=len {
                    // SAFETY: `src_ptr` is valid for shared reads.
                    let src_child = unsafe { BranchNode::child_at(src_ptr, i) };
                    // SAFETY: `src_child` is valid for shared reads.
                    let cloned_child = unsafe { src_child.clone_subtree(first_leaf, last_leaf) };
                    // SAFETY: `dst_ptr` and `cloned_child` are uniquely owned.
                    unsafe {
                        dst_ptr.children_ptr().add(i).write(cloned_child.to_erased());
                        cloned_child.set_parent(Some(dst_ptr));
                    }
                    guard.cloned_children = i + 1;
                }

                guard.branch.take();
                NodePtr::Branch(dst_ptr)
            }
        }
    }
}
