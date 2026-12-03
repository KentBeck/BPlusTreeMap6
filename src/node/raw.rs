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

use alloc::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use core::marker::PhantomData;
use core::mem::{align_of, size_of};
use core::ptr::{self, NonNull};
use core::slice;

pub(crate) type ErasedPtr = NonNull<u8>;

#[inline]
const fn align_up(offset: usize, align: usize) -> usize {
    (offset + align - 1) & !(align - 1)
}

#[inline]
const fn max_usize(a: usize, b: usize) -> usize {
    if a > b { a } else { b }
}

/// Compile-time adaptive `LeafNode` capacity for `(K, V)` (always even and `>= 4`).
///
/// Targets ~256 bytes of keys per leaf (keeping SoA key search cache-hot even for large `V`),
/// while capping total leaf payload at 8 KiB so huge types stay compact.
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
        let clamped = if raw < MIN_CAP {
            MIN_CAP
        } else if raw > MAX_CAP {
            MAX_CAP
        } else {
            raw
        };
        let even = clamped & !1;
        if even < MIN_CAP { MIN_CAP } else { even }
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
        let raw = TARGET_BRANCH_BYTES / slot_size;
        let clamped = if raw < MIN_CAP {
            MIN_CAP
        } else if raw > MAX_CAP {
            MAX_CAP
        } else {
            raw
        };
        let even = clamped & !1;
        if even < MIN_CAP { MIN_CAP } else { even }
    }
}

/// Minimum separator occupancy of a non-root `BranchNode` for `K`.
#[inline]
pub(crate) const fn branch_min<K>() -> usize {
    branch_cap::<K>() / 2
}

/// Covariant, provenance-preserving pointer to a `LeafNode` heap block.
pub(crate) struct LeafPtr<K, V>(NonNull<u8>, PhantomData<(K, V)>);

impl<K, V> Clone for LeafPtr<K, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for LeafPtr<K, V> {}

impl<K, V> PartialEq for LeafPtr<K, V> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<K, V> Eq for LeafPtr<K, V> {}

impl<K, V> core::fmt::Debug for LeafPtr<K, V> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_tuple("LeafPtr").field(&self.0).finish()
    }
}

impl<K, V> LeafPtr<K, V> {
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
    fn base(self) -> *mut u8 {
        self.0.as_ptr()
    }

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

/// Covariant, provenance-preserving pointer to a `BranchNode` heap block.
pub(crate) struct BranchPtr<K, V>(NonNull<u8>, PhantomData<(K, V)>);

impl<K, V> Clone for BranchPtr<K, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V> Copy for BranchPtr<K, V> {}

impl<K, V> PartialEq for BranchPtr<K, V> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<K, V> Eq for BranchPtr<K, V> {}

impl<K, V> core::fmt::Debug for BranchPtr<K, V> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_tuple("BranchPtr").field(&self.0).finish()
    }
}

impl<K, V> BranchPtr<K, V> {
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
    fn base(self) -> *mut u8 {
        self.0.as_ptr()
    }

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
struct LeafSpec<K, V>(PhantomData<(K, V)>);

impl<K, V> LeafSpec<K, V> {
    const CAP: usize = leaf_cap::<K, V>();
    const KEYS_OFFSET: usize = align_up(size_of::<LeafHeader<K, V>>(), align_of::<K>());
    const VALS_OFFSET: usize = align_up(
        Self::KEYS_OFFSET + Self::CAP * size_of::<K>(),
        align_of::<V>(),
    );
    const ALIGN: usize = max_usize(
        align_of::<LeafHeader<K, V>>(),
        max_usize(align_of::<K>(), align_of::<V>()),
    );
    const SIZE: usize = align_up(Self::VALS_OFFSET + Self::CAP * size_of::<V>(), Self::ALIGN);
    const LAYOUT: Layout = match Layout::from_size_align(Self::SIZE, Self::ALIGN) {
        Ok(layout) => layout,
        Err(_) => panic!("LeafNode layout overflow"),
    };
}

/// Compile-time layout constants for a `BranchNode` block of `(K, V)`.
struct BranchSpec<K, V>(PhantomData<(K, V)>);

impl<K, V> BranchSpec<K, V> {
    const CAP: usize = branch_cap::<K>();
    const KEYS_OFFSET: usize = align_up(size_of::<BranchHeader<K, V>>(), align_of::<K>());
    const CHILDREN_OFFSET: usize = align_up(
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
    const LAYOUT: Layout = match Layout::from_size_align(Self::SIZE, Self::ALIGN) {
        Ok(layout) => layout,
        Err(_) => panic!("BranchNode layout overflow"),
    };
}

/// Helper guard ensuring values are dropped even if dropping keys panics.
struct SliceDropGuard<T>(*mut [T]);

impl<T> Drop for SliceDropGuard<T> {
    fn drop(&mut self) {
        // SAFETY: Caller passes a valid pointer to initialized elements that must be dropped once.
        unsafe {
            ptr::drop_in_place(self.0);
        }
    }
}

/// Helper guard ensuring a `LeafNode` block is deallocated even if dropping entries panics.
struct LeafBlockDeallocGuard<K, V>(LeafPtr<K, V>);

impl<K, V> Drop for LeafBlockDeallocGuard<K, V> {
    fn drop(&mut self) {
        // SAFETY: `self.0` was allocated with `LeafSpec::<K, V>::LAYOUT` and is uniquely owned.
        unsafe {
            dealloc(self.0.base(), LeafSpec::<K, V>::LAYOUT);
        }
    }
}

/// Helper guard ensuring a `BranchNode` block is deallocated even if dropping keys panics.
struct BranchBlockDeallocGuard<K, V>(BranchPtr<K, V>);

impl<K, V> Drop for BranchBlockDeallocGuard<K, V> {
    fn drop(&mut self) {
        // SAFETY: `self.0` was allocated with `BranchSpec::<K, V>::LAYOUT` and is uniquely owned.
        unsafe {
            dealloc(self.0.base(), BranchSpec::<K, V>::LAYOUT);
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

    /// Recursively drops and deallocates the entire subtree rooted at `self` (panic-safe).
    ///
    /// # Safety
    /// `self` must be the unique owning root of a valid subtree whose nodes are not aliased.
    pub(crate) unsafe fn drop_subtree(self) {
        match self {
            NodePtr::Leaf(leaf) => {
                // SAFETY: `leaf` is uniquely owned.
                unsafe {
                    LeafNode::dealloc(leaf);
                }
            }
            NodePtr::Branch(branch) => {
                struct BranchDropGuard<K, V> {
                    branch: BranchPtr<K, V>,
                    next_child: usize,
                    num_children: usize,
                    height: u16,
                }
                impl<K, V> BranchDropGuard<K, V> {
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
                                child.drop_subtree();
                            }
                        }
                    }
                }
                impl<K, V> Drop for BranchDropGuard<K, V> {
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
                let mut guard = BranchDropGuard {
                    branch,
                    next_child: 0,
                    num_children,
                    height,
                };
                guard.drop_remaining();
            }
        }
    }

    /// Recursively drops and deallocates only the `BranchNode`s in the subtree rooted at `self`,
    /// leaving all `LeafNode`s completely untouched. Used by `IntoIter`.
    ///
    /// # Safety
    /// `self` must be the unique owning root of a valid subtree whose `BranchNode`s are not aliased.
    pub(crate) unsafe fn free_branches_only(self) {
        let NodePtr::Branch(branch) = self else {
            return;
        };

        struct BranchOnlyGuard<K, V> {
            branch: BranchPtr<K, V>,
            next_child: usize,
            num_children: usize,
        }
        impl<K, V> BranchOnlyGuard<K, V> {
            fn free_remaining(&mut self) {
                while self.next_child < self.num_children {
                    let i = self.next_child;
                    self.next_child += 1;
                    // SAFETY: Only constructed with `num_children > 0` when `height > 1`.
                    let child = unsafe {
                        let raw = *self.branch.children_ptr().add(i);
                        NodePtr::Branch(BranchPtr::<K, V>::from_erased(raw))
                    };
                    // SAFETY: Each child branch is uniquely owned by this subtree.
                    unsafe {
                        child.free_branches_only();
                    }
                }
            }
        }
        impl<K, V> Drop for BranchOnlyGuard<K, V> {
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
                self.free_remaining();
            }
        }

        // SAFETY: `branch` is valid and uniquely owned.
        let (num_children, height) = unsafe {
            let h = &*branch.hdr_ptr();
            (h.len as usize + 1, h.height)
        };
        let mut guard = BranchOnlyGuard {
            branch,
            next_child: 0,
            num_children: if height > 1 { num_children } else { 0 },
        };
        guard.free_remaining();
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

/// Namespace of low-level operations on `LeafPtr<K, V>` blocks.
pub(crate) struct LeafNode;

impl LeafNode {
    /// Allocates a new empty `LeafNode` heap block sized for `(K, V)`.
    #[inline]
    pub(crate) fn alloc<K, V>() -> LeafPtr<K, V> {
        let layout = LeafSpec::<K, V>::LAYOUT;
        // SAFETY: `LeafHeader` has non-zero size, so `layout.size() > 0`.
        let raw = unsafe { alloc(layout) };
        let Some(nn) = NonNull::new(raw) else {
            handle_alloc_error(layout);
        };
        let ptr = LeafPtr::from_erased(nn);
        // SAFETY: `ptr` was just allocated with `LeafSpec::LAYOUT` and offset 0 holds `LeafHeader`.
        unsafe {
            ptr.hdr_ptr().write(LeafHeader {
                len: 0,
                parent: None,
                prev: None,
                next: None,
            });
        }
        ptr
    }

    /// Drops all initialized `(K, V)` entries in `ptr` (panic-safely) and frees the block.
    ///
    /// # Safety
    /// `ptr` must have been allocated by `LeafNode::alloc` and must be uniquely owned.
    #[inline]
    pub(crate) unsafe fn dealloc<K, V>(ptr: LeafPtr<K, V>) {
        // SAFETY: Caller guarantees unique ownership of `ptr`.
        let len = unsafe { (*ptr.hdr_ptr()).len as usize };
        // SAFETY: Dropping `0..len` and freeing the allocation.
        unsafe {
            Self::drop_range_and_dealloc(ptr, 0, len);
        }
    }

    /// Drops `keys[start..end]` and `vals[start..end]` (panic-safely) and frees the block.
    ///
    /// # Safety
    /// `ptr` must be uniquely owned, and `start..end` must be the exact initialized range
    /// remaining in `ptr`.
    pub(crate) unsafe fn drop_range_and_dealloc<K, V>(
        ptr: LeafPtr<K, V>,
        start: usize,
        end: usize,
    ) {
        debug_assert!(start <= end && end <= LeafSpec::<K, V>::CAP);
        let _block_guard = LeafBlockDeallocGuard(ptr);
        // SAFETY: `ptr` is uniquely owned.
        unsafe {
            (*ptr.hdr_ptr()).len = 0;
        }
        let count = end - start;
        if count == 0 {
            return;
        }
        // SAFETY: `start..end` are initialized and uniquely owned.
        unsafe {
            let keys_ptr = ptr::slice_from_raw_parts_mut(ptr.keys_ptr().add(start), count);
            let vals_ptr = ptr::slice_from_raw_parts_mut(ptr.vals_ptr().add(start), count);
            let _vals_guard = SliceDropGuard(vals_ptr);
            ptr::drop_in_place(keys_ptr);
        }
    }

    #[inline]
    pub(crate) unsafe fn len<K, V>(ptr: LeafPtr<K, V>) -> usize {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).len as usize }
    }

    #[inline]
    pub(crate) unsafe fn is_full<K, V>(ptr: LeafPtr<K, V>) -> bool {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { Self::len(ptr) == LeafSpec::<K, V>::CAP }
    }

    #[inline]
    pub(crate) unsafe fn next<K, V>(ptr: LeafPtr<K, V>) -> Option<LeafPtr<K, V>> {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).next }
    }

    #[inline]
    pub(crate) unsafe fn prev<K, V>(ptr: LeafPtr<K, V>) -> Option<LeafPtr<K, V>> {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).prev }
    }

    #[inline]
    pub(crate) unsafe fn parent<K, V>(ptr: LeafPtr<K, V>) -> Option<BranchPtr<K, V>> {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).parent }
    }

    #[inline]
    pub(crate) unsafe fn keys<'a, K, V>(ptr: LeafPtr<K, V>) -> &'a [K] {
        // SAFETY: Caller guarantees `ptr` is valid for `'a`.
        unsafe {
            let len = Self::len(ptr);
            slice::from_raw_parts(ptr.keys_ptr(), len)
        }
    }

    #[inline]
    pub(crate) unsafe fn key_at<'a, K, V>(ptr: LeafPtr<K, V>, idx: usize) -> &'a K {
        // SAFETY: Caller guarantees `ptr` is valid for `'a` and `idx < len`.
        unsafe {
            debug_assert!(idx < Self::len(ptr));
            &*ptr.keys_ptr().add(idx)
        }
    }

    #[inline]
    pub(crate) unsafe fn val_at<'a, K, V>(ptr: LeafPtr<K, V>, idx: usize) -> &'a V {
        // SAFETY: Caller guarantees `ptr` is valid for `'a` and `idx < len`.
        unsafe {
            debug_assert!(idx < Self::len(ptr));
            &*ptr.vals_ptr().add(idx)
        }
    }

    #[inline]
    pub(crate) unsafe fn val_mut_at<'a, K, V>(ptr: LeafPtr<K, V>, idx: usize) -> &'a mut V {
        // SAFETY: Caller guarantees exclusive access to slot `idx` for `'a`.
        unsafe {
            debug_assert!(idx < Self::len(ptr));
            &mut *ptr.vals_ptr().add(idx)
        }
    }

    #[inline]
    pub(crate) unsafe fn kv_at<'a, K, V>(ptr: LeafPtr<K, V>, idx: usize) -> (&'a K, &'a V) {
        // SAFETY: Caller guarantees `ptr` is valid for `'a` and `idx < len`.
        unsafe {
            debug_assert!(idx < Self::len(ptr));
            (&*ptr.keys_ptr().add(idx), &*ptr.vals_ptr().add(idx))
        }
    }

    #[inline]
    pub(crate) unsafe fn kv_mut_at<'a, K, V>(ptr: LeafPtr<K, V>, idx: usize) -> (&'a K, &'a mut V) {
        // SAFETY: Caller guarantees exclusive access to slot `idx` for `'a`; `keys`/`vals` are disjoint.
        unsafe {
            debug_assert!(idx < Self::len(ptr));
            (&*ptr.keys_ptr().add(idx), &mut *ptr.vals_ptr().add(idx))
        }
    }

    #[inline]
    pub(crate) unsafe fn replace_val<K, V>(ptr: LeafPtr<K, V>, idx: usize, val: V) -> V {
        // SAFETY: Caller guarantees exclusive access to `ptr` and `idx < len`.
        unsafe { core::mem::replace(Self::val_mut_at(ptr, idx), val) }
    }

    /// Inserts `(key, val)` at `idx`, shifting `idx..len` right by 1.
    ///
    /// # Safety
    /// `ptr` must be exclusively accessible with `len < LeafSpec::CAP` and `idx <= len`.
    pub(crate) unsafe fn insert_at<K, V>(ptr: LeafPtr<K, V>, idx: usize, key: K, val: V) {
        // SAFETY: Caller guarantees exclusive access and room in leaf.
        unsafe {
            let len = Self::len(ptr);
            debug_assert!(len < LeafSpec::<K, V>::CAP);
            debug_assert!(idx <= len);
            let k_base = ptr.keys_ptr();
            let v_base = ptr.vals_ptr();
            let tail = len - idx;
            if tail > 0 {
                ptr::copy(k_base.add(idx), k_base.add(idx + 1), tail);
                ptr::copy(v_base.add(idx), v_base.add(idx + 1), tail);
            }
            k_base.add(idx).write(key);
            v_base.add(idx).write(val);
            (*ptr.hdr_ptr()).len = (len + 1) as u16;
        }
    }

    /// Removes and returns `(K, V)` at `idx`, shifting `idx + 1..len` left by 1.
    ///
    /// # Safety
    /// `ptr` must be exclusively accessible with `idx < len`.
    pub(crate) unsafe fn remove_at<K, V>(ptr: LeafPtr<K, V>, idx: usize) -> (K, V) {
        // SAFETY: Caller guarantees exclusive access and `idx < len`.
        unsafe {
            let len = Self::len(ptr);
            debug_assert!(idx < len);
            let k_base = ptr.keys_ptr();
            let v_base = ptr.vals_ptr();
            let k = k_base.add(idx).read();
            let v = v_base.add(idx).read();
            let tail = len - idx - 1;
            if tail > 0 {
                ptr::copy(k_base.add(idx + 1), k_base.add(idx), tail);
                ptr::copy(v_base.add(idx + 1), v_base.add(idx), tail);
            }
            (*ptr.hdr_ptr()).len = (len - 1) as u16;
            (k, v)
        }
    }

    /// Splits a full `LeafNode` while inserting `(key, val)` at `idx`.
    /// Returns `(separator_key, new_right_leaf_ptr)` and splices `right` after `self_ptr`.
    ///
    /// Panic-safe: `K::clone` and allocation happen before any raw memory moves.
    ///
    /// # Safety
    /// `self_ptr` must be exclusively accessible and full (`len == LeafSpec::CAP`).
    pub(crate) unsafe fn split_and_insert<K: Clone, V>(
        self_ptr: LeafPtr<K, V>,
        idx: usize,
        key: K,
        val: V,
    ) -> (K, LeafPtr<K, V>) {
        let cap = LeafSpec::<K, V>::CAP;
        let split_at = cap / 2;
        let right_len = (cap + 1) - split_at;

        // SAFETY: Caller guarantees exclusive access to full leaf `self_ptr`.
        unsafe {
            debug_assert_eq!(Self::len(self_ptr), cap);
            debug_assert!(idx <= cap);

            // Clone separator FIRST so any panic leaves `self_ptr` untouched.
            let sep = if idx == split_at {
                key.clone()
            } else if idx < split_at {
                Self::key_at(self_ptr, split_at - 1).clone()
            } else {
                Self::key_at(self_ptr, split_at).clone()
            };

            let right_ptr = Self::alloc::<K, V>();
            let lk = self_ptr.keys_ptr();
            let lv = self_ptr.vals_ptr();
            let rk = right_ptr.keys_ptr();
            let rv = right_ptr.vals_ptr();

            if idx < split_at {
                let move_start = split_at - 1;
                debug_assert_eq!(cap - move_start, right_len);
                ptr::copy_nonoverlapping(lk.add(move_start), rk, right_len);
                ptr::copy_nonoverlapping(lv.add(move_start), rv, right_len);

                let shift = move_start - idx;
                if shift > 0 {
                    ptr::copy(lk.add(idx), lk.add(idx + 1), shift);
                    ptr::copy(lv.add(idx), lv.add(idx + 1), shift);
                }
                lk.add(idx).write(key);
                lv.add(idx).write(val);
            } else {
                let right_idx = idx - split_at;
                let right_after = cap - idx;
                debug_assert_eq!(right_idx + 1 + right_after, right_len);
                if right_idx > 0 {
                    ptr::copy_nonoverlapping(lk.add(split_at), rk, right_idx);
                    ptr::copy_nonoverlapping(lv.add(split_at), rv, right_idx);
                }
                rk.add(right_idx).write(key);
                rv.add(right_idx).write(val);
                if right_after > 0 {
                    ptr::copy_nonoverlapping(lk.add(idx), rk.add(right_idx + 1), right_after);
                    ptr::copy_nonoverlapping(lv.add(idx), rv.add(right_idx + 1), right_after);
                }
            }

            (*self_ptr.hdr_ptr()).len = split_at as u16;
            (*right_ptr.hdr_ptr()).len = right_len as u16;

            // Splice `right_ptr` into the doubly-linked leaf chain right after `self_ptr`.
            let old_next = (*self_ptr.hdr_ptr()).next;
            (*right_ptr.hdr_ptr()).prev = Some(self_ptr);
            (*right_ptr.hdr_ptr()).next = old_next;
            (*self_ptr.hdr_ptr()).next = Some(right_ptr);
            if let Some(next_ptr) = old_next {
                (*next_ptr.hdr_ptr()).prev = Some(right_ptr);
            }

            (sep, right_ptr)
        }
    }

    /// Appends all entries from `right_ptr` onto `left_ptr`, empties `right_ptr`,
    /// and unlinks `right_ptr` from the doubly-linked leaf chain.
    ///
    /// # Safety
    /// `left_ptr` and `right_ptr` must be distinct, exclusively accessible adjacent leaves
    /// with `left.len + right.len <= LeafSpec::CAP`.
    pub(crate) unsafe fn merge_from_right<K, V>(left_ptr: LeafPtr<K, V>, right_ptr: LeafPtr<K, V>) {
        debug_assert_ne!(left_ptr, right_ptr);
        // SAFETY: Distinct, exclusively accessible leaves.
        unsafe {
            let l_len = Self::len(left_ptr);
            let r_len = Self::len(right_ptr);
            debug_assert!(l_len + r_len <= LeafSpec::<K, V>::CAP);

            if r_len > 0 {
                ptr::copy_nonoverlapping(
                    right_ptr.keys_ptr(),
                    left_ptr.keys_ptr().add(l_len),
                    r_len,
                );
                ptr::copy_nonoverlapping(
                    right_ptr.vals_ptr(),
                    left_ptr.vals_ptr().add(l_len),
                    r_len,
                );
                (*left_ptr.hdr_ptr()).len = (l_len + r_len) as u16;
                (*right_ptr.hdr_ptr()).len = 0;
            }

            let after = (*right_ptr.hdr_ptr()).next;
            (*left_ptr.hdr_ptr()).next = after;
            if let Some(after_ptr) = after {
                (*after_ptr.hdr_ptr()).prev = Some(left_ptr);
            }
            (*right_ptr.hdr_ptr()).prev = None;
            (*right_ptr.hdr_ptr()).next = None;
        }
    }

    /// Borrows the last entry from `left_ptr` into the front of `right_ptr`.
    /// Returns the new separator key for the parent `BranchNode`.
    ///
    /// # Safety
    /// `left_ptr` and `right_ptr` must be distinct, exclusively accessible leaves with
    /// `left.len > leaf_min` and `right.len < leaf_cap`.
    pub(crate) unsafe fn borrow_from_left<K: Clone, V>(
        left_ptr: LeafPtr<K, V>,
        right_ptr: LeafPtr<K, V>,
    ) -> K {
        debug_assert_ne!(left_ptr, right_ptr);
        // SAFETY: Distinct, exclusively accessible leaves.
        unsafe {
            let l_len = Self::len(left_ptr);
            debug_assert!(l_len > leaf_min::<K, V>());
            debug_assert!(Self::len(right_ptr) < LeafSpec::<K, V>::CAP);

            let new_sep = Self::key_at(left_ptr, l_len - 1).clone();
            let (k, v) = Self::remove_at(left_ptr, l_len - 1);
            Self::insert_at(right_ptr, 0, k, v);
            new_sep
        }
    }

    /// Borrows the first entry from `right_ptr` into the back of `left_ptr`.
    /// Returns the new separator key for the parent `BranchNode` (the new `right[0]`).
    ///
    /// # Safety
    /// `left_ptr` and `right_ptr` must be distinct, exclusively accessible leaves with
    /// `right.len > leaf_min` and `left.len < leaf_cap`.
    pub(crate) unsafe fn borrow_from_right<K: Clone, V>(
        left_ptr: LeafPtr<K, V>,
        right_ptr: LeafPtr<K, V>,
    ) -> K {
        debug_assert_ne!(left_ptr, right_ptr);
        // SAFETY: Distinct, exclusively accessible leaves.
        unsafe {
            debug_assert!(Self::len(right_ptr) > leaf_min::<K, V>());
            debug_assert!(Self::len(left_ptr) < LeafSpec::<K, V>::CAP);

            let new_sep = Self::key_at(right_ptr, 1).clone();
            let (k, v) = Self::remove_at(right_ptr, 0);
            let l_len = Self::len(left_ptr);
            Self::insert_at(left_ptr, l_len, k, v);
            new_sep
        }
    }
}

/// Namespace of low-level operations on `BranchPtr<K, V>` blocks.
pub(crate) struct BranchNode;

impl BranchNode {
    /// Allocates a new `BranchNode` block at `height` (must be `>= 1`) with 0 keys.
    #[inline]
    pub(crate) fn alloc<K, V>(height: u16) -> BranchPtr<K, V> {
        debug_assert!(height >= 1);
        let layout = BranchSpec::<K, V>::LAYOUT;
        // SAFETY: `BranchHeader` has non-zero size, so `layout.size() > 0`.
        let raw = unsafe { alloc(layout) };
        let Some(nn) = NonNull::new(raw) else {
            handle_alloc_error(layout);
        };
        let ptr = BranchPtr::from_erased(nn);
        // SAFETY: `ptr` was just allocated with `BranchSpec::LAYOUT`.
        unsafe {
            ptr.hdr_ptr().write(BranchHeader {
                len: 0,
                height,
                parent: None,
            });
        }
        ptr
    }

    /// Drops the initialized separator keys of `ptr` (NOT its children) and frees the block.
    ///
    /// # Safety
    /// `ptr` must have been allocated by `BranchNode::alloc` and must be uniquely owned.
    #[inline]
    pub(crate) unsafe fn dealloc<K, V>(ptr: BranchPtr<K, V>) {
        let _block_guard = BranchBlockDeallocGuard(ptr);
        // SAFETY: `ptr` is uniquely owned.
        unsafe {
            let len = (*ptr.hdr_ptr()).len as usize;
            (*ptr.hdr_ptr()).len = 0;
            if len > 0 {
                let keys_ptr = ptr::slice_from_raw_parts_mut(ptr.keys_ptr(), len);
                ptr::drop_in_place(keys_ptr);
            }
        }
    }

    /// Creates a new root `BranchNode` with two children and a single separator key.
    ///
    /// # Safety
    /// `left` and `right` must be valid, exclusively accessible nodes at height `height - 1`.
    pub(crate) unsafe fn new_root<K, V>(
        height: u16,
        left: NodePtr<K, V>,
        sep: K,
        right: NodePtr<K, V>,
    ) -> BranchPtr<K, V> {
        let ptr = Self::alloc::<K, V>(height);
        // SAFETY: `ptr` was just allocated and is uniquely owned.
        unsafe {
            ptr.keys_ptr().write(sep);
            ptr.children_ptr().write(left.to_erased());
            ptr.children_ptr().add(1).write(right.to_erased());
            (*ptr.hdr_ptr()).len = 1;
            left.set_parent(Some(ptr));
            right.set_parent(Some(ptr));
        }
        ptr
    }

    #[inline]
    pub(crate) unsafe fn len<K, V>(ptr: BranchPtr<K, V>) -> usize {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).len as usize }
    }

    #[inline]
    pub(crate) unsafe fn height<K, V>(ptr: BranchPtr<K, V>) -> usize {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).height as usize }
    }

    #[inline]
    pub(crate) unsafe fn parent<K, V>(ptr: BranchPtr<K, V>) -> Option<BranchPtr<K, V>> {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { (*ptr.hdr_ptr()).parent }
    }

    #[inline]
    pub(crate) unsafe fn is_full<K, V>(ptr: BranchPtr<K, V>) -> bool {
        // SAFETY: Caller guarantees `ptr` is valid.
        unsafe { Self::len(ptr) == BranchSpec::<K, V>::CAP }
    }

    #[inline]
    pub(crate) unsafe fn keys<'a, K, V>(ptr: BranchPtr<K, V>) -> &'a [K] {
        // SAFETY: Caller guarantees `ptr` is valid for `'a`.
        unsafe {
            let len = Self::len(ptr);
            slice::from_raw_parts(ptr.keys_ptr(), len)
        }
    }

    #[inline]
    pub(crate) unsafe fn replace_key<K, V>(ptr: BranchPtr<K, V>, idx: usize, key: K) -> K {
        // SAFETY: Caller guarantees exclusive access and `idx < len`.
        unsafe {
            debug_assert!(idx < Self::len(ptr));
            core::mem::replace(&mut *ptr.keys_ptr().add(idx), key)
        }
    }

    #[inline]
    pub(crate) unsafe fn child_at<K, V>(ptr: BranchPtr<K, V>, idx: usize) -> NodePtr<K, V> {
        // SAFETY: Caller guarantees `ptr` is valid and `idx <= len`.
        unsafe {
            debug_assert!(idx <= Self::len(ptr));
            let raw = *ptr.children_ptr().add(idx);
            if (*ptr.hdr_ptr()).height == 1 {
                NodePtr::Leaf(LeafPtr::from_erased(raw))
            } else {
                NodePtr::Branch(BranchPtr::from_erased(raw))
            }
        }
    }

    /// Finds the slot index of `child` inside `children[..=len]`.
    #[inline]
    pub(crate) unsafe fn index_of_child<K, V>(ptr: BranchPtr<K, V>, child: ErasedPtr) -> usize {
        // SAFETY: Caller guarantees `ptr` is valid and `children[..=len]` are initialized.
        unsafe {
            let count = Self::len(ptr) + 1;
            let slice = slice::from_raw_parts(ptr.children_ptr(), count);
            slice
                .iter()
                .position(|&p| p == child)
                .expect("child pointer not found in parent BranchNode")
        }
    }

    /// Sets `parent = Some(self_ptr)` on children in `start..end`.
    ///
    /// # Safety
    /// `self_ptr` and its children in `start..end` must be exclusively accessible.
    pub(crate) unsafe fn sync_children_parents<K, V>(
        self_ptr: BranchPtr<K, V>,
        start: usize,
        end: usize,
    ) {
        // SAFETY: Caller guarantees exclusive access.
        unsafe {
            debug_assert!(end <= Self::len(self_ptr) + 1);
            for i in start..end {
                Self::child_at(self_ptr, i).set_parent(Some(self_ptr));
            }
        }
    }

    /// Inserts `(sep, right_child)` at key index `idx` (`right_child` at `children[idx + 1]`).
    ///
    /// # Safety
    /// `self_ptr` must be non-full and exclusively accessible along with `right_child`.
    pub(crate) unsafe fn insert_at<K, V>(
        self_ptr: BranchPtr<K, V>,
        idx: usize,
        sep: K,
        right_child: NodePtr<K, V>,
    ) {
        // SAFETY: Caller guarantees exclusive access.
        unsafe {
            let len = Self::len(self_ptr);
            debug_assert!(len < BranchSpec::<K, V>::CAP);
            debug_assert!(idx <= len);

            let k_base = self_ptr.keys_ptr();
            let c_base = self_ptr.children_ptr();
            let key_tail = len - idx;
            if key_tail > 0 {
                ptr::copy(k_base.add(idx), k_base.add(idx + 1), key_tail);
                ptr::copy(c_base.add(idx + 1), c_base.add(idx + 2), key_tail);
            }
            k_base.add(idx).write(sep);
            c_base.add(idx + 1).write(right_child.to_erased());
            (*self_ptr.hdr_ptr()).len = (len + 1) as u16;

            right_child.set_parent(Some(self_ptr));
        }
    }

    /// Splits a full `BranchNode` while inserting `(sep, right_child)` at key index `idx`.
    /// Returns `(promoted_key, new_right_branch_ptr)` without cloning any keys.
    ///
    /// # Safety
    /// `self_ptr` must be full and exclusively accessible along with its children and `right_child`.
    pub(crate) unsafe fn split_and_insert<K, V>(
        self_ptr: BranchPtr<K, V>,
        idx: usize,
        sep: K,
        right_child: NodePtr<K, V>,
    ) -> (K, BranchPtr<K, V>) {
        let cap = BranchSpec::<K, V>::CAP;
        let mid = cap / 2;
        let right_len = cap - mid;

        // SAFETY: Caller guarantees exclusive access.
        unsafe {
            debug_assert_eq!(Self::len(self_ptr), cap);
            debug_assert!(idx <= cap);

            let height = (*self_ptr.hdr_ptr()).height;
            let right_ptr = Self::alloc::<K, V>(height);

            let lk = self_ptr.keys_ptr();
            let lc = self_ptr.children_ptr();
            let rk = right_ptr.keys_ptr();
            let rc = right_ptr.children_ptr();

            let promoted: K;

            if idx < mid {
                promoted = lk.add(mid - 1).read();
                ptr::copy_nonoverlapping(lk.add(mid), rk, right_len);
                ptr::copy_nonoverlapping(lc.add(mid), rc, right_len + 1);

                let shift = (mid - 1) - idx;
                if shift > 0 {
                    ptr::copy(lk.add(idx), lk.add(idx + 1), shift);
                    ptr::copy(lc.add(idx + 1), lc.add(idx + 2), shift);
                }
                lk.add(idx).write(sep);
                lc.add(idx + 1).write(right_child.to_erased());
            } else if idx == mid {
                promoted = sep;
                ptr::copy_nonoverlapping(lk.add(mid), rk, right_len);
                rc.write(right_child.to_erased());
                ptr::copy_nonoverlapping(lc.add(mid + 1), rc.add(1), right_len);
            } else {
                promoted = lk.add(mid).read();
                let r_idx = idx - (mid + 1);
                let r_after = cap - idx;
                debug_assert_eq!(r_idx + 1 + r_after, right_len);

                if r_idx > 0 {
                    ptr::copy_nonoverlapping(lk.add(mid + 1), rk, r_idx);
                }
                rk.add(r_idx).write(sep);
                if r_after > 0 {
                    ptr::copy_nonoverlapping(lk.add(idx), rk.add(r_idx + 1), r_after);
                }

                ptr::copy_nonoverlapping(lc.add(mid + 1), rc, r_idx + 1);
                rc.add(r_idx + 1).write(right_child.to_erased());
                if r_after > 0 {
                    ptr::copy_nonoverlapping(lc.add(idx + 1), rc.add(r_idx + 2), r_after);
                }
            }

            (*self_ptr.hdr_ptr()).len = mid as u16;
            (*right_ptr.hdr_ptr()).len = right_len as u16;

            if idx < mid {
                right_child.set_parent(Some(self_ptr));
            }
            Self::sync_children_parents(right_ptr, 0, right_len + 1);

            (promoted, right_ptr)
        }
    }

    /// Removes separator key at `key_idx` and child at `key_idx + 1`.
    ///
    /// # Safety
    /// `self_ptr` must be exclusively accessible with `key_idx < len`.
    pub(crate) unsafe fn remove_key_and_right_child<K, V>(
        self_ptr: BranchPtr<K, V>,
        key_idx: usize,
    ) -> (K, NodePtr<K, V>) {
        // SAFETY: Caller guarantees exclusive access.
        unsafe {
            let len = Self::len(self_ptr);
            debug_assert!(key_idx < len);

            let k_base = self_ptr.keys_ptr();
            let c_base = self_ptr.children_ptr();
            let removed_key = k_base.add(key_idx).read();
            let removed_child = Self::child_at(self_ptr, key_idx + 1);

            let tail = len - key_idx - 1;
            if tail > 0 {
                ptr::copy(k_base.add(key_idx + 1), k_base.add(key_idx), tail);
                ptr::copy(c_base.add(key_idx + 2), c_base.add(key_idx + 1), tail);
            }
            (*self_ptr.hdr_ptr()).len = (len - 1) as u16;

            (removed_key, removed_child)
        }
    }

    /// Rotates one key/child from `children[key_idx]` through `keys[key_idx]` into `children[key_idx + 1]`.
    ///
    /// # Safety
    /// `parent_ptr` must have `BranchNode` children, `key_idx < parent.len()`, and exclusive access.
    pub(crate) unsafe fn rotate_from_left<K, V>(parent_ptr: BranchPtr<K, V>, key_idx: usize) {
        // SAFETY: Caller guarantees exclusive access and branch children.
        unsafe {
            let left_ptr = match Self::child_at(parent_ptr, key_idx) {
                NodePtr::Branch(b) => b,
                NodePtr::Leaf(_) => unreachable!("rotate_from_left requires branch children"),
            };
            let right_ptr = match Self::child_at(parent_ptr, key_idx + 1) {
                NodePtr::Branch(b) => b,
                NodePtr::Leaf(_) => unreachable!("rotate_from_left requires branch children"),
            };
            let parent_sep = parent_ptr.keys_ptr().add(key_idx).read();

            let l_len = Self::len(left_ptr);
            let r_len = Self::len(right_ptr);
            debug_assert!(l_len > branch_min::<K>());
            debug_assert!(r_len < BranchSpec::<K, V>::CAP);

            let promoted = left_ptr.keys_ptr().add(l_len - 1).read();
            let moved_child = *left_ptr.children_ptr().add(l_len);
            (*left_ptr.hdr_ptr()).len = (l_len - 1) as u16;

            let rk = right_ptr.keys_ptr();
            let rc = right_ptr.children_ptr();
            if r_len > 0 {
                ptr::copy(rk, rk.add(1), r_len);
            }
            ptr::copy(rc, rc.add(1), r_len + 1);
            rk.write(parent_sep);
            rc.write(moved_child);
            (*right_ptr.hdr_ptr()).len = (r_len + 1) as u16;

            Self::child_at(right_ptr, 0).set_parent(Some(right_ptr));
            parent_ptr.keys_ptr().add(key_idx).write(promoted);
        }
    }

    /// Rotates one key/child from `children[key_idx + 1]` through `keys[key_idx]` into `children[key_idx]`.
    ///
    /// # Safety
    /// `parent_ptr` must have `BranchNode` children, `key_idx < parent.len()`, and exclusive access.
    pub(crate) unsafe fn rotate_from_right<K, V>(parent_ptr: BranchPtr<K, V>, key_idx: usize) {
        // SAFETY: Caller guarantees exclusive access and branch children.
        unsafe {
            let left_ptr = match Self::child_at(parent_ptr, key_idx) {
                NodePtr::Branch(b) => b,
                NodePtr::Leaf(_) => unreachable!("rotate_from_right requires branch children"),
            };
            let right_ptr = match Self::child_at(parent_ptr, key_idx + 1) {
                NodePtr::Branch(b) => b,
                NodePtr::Leaf(_) => unreachable!("rotate_from_right requires branch children"),
            };
            let parent_sep = parent_ptr.keys_ptr().add(key_idx).read();

            let l_len = Self::len(left_ptr);
            let r_len = Self::len(right_ptr);
            debug_assert!(r_len > branch_min::<K>());
            debug_assert!(l_len < BranchSpec::<K, V>::CAP);

            let rk = right_ptr.keys_ptr();
            let rc = right_ptr.children_ptr();
            let promoted = rk.read();
            let moved_child = *rc;

            let new_r_len = r_len - 1;
            if new_r_len > 0 {
                ptr::copy(rk.add(1), rk, new_r_len);
            }
            ptr::copy(rc.add(1), rc, new_r_len + 1);
            (*right_ptr.hdr_ptr()).len = new_r_len as u16;

            left_ptr.keys_ptr().add(l_len).write(parent_sep);
            left_ptr.children_ptr().add(l_len + 1).write(moved_child);
            (*left_ptr.hdr_ptr()).len = (l_len + 1) as u16;

            Self::child_at(left_ptr, l_len + 1).set_parent(Some(left_ptr));
            parent_ptr.keys_ptr().add(key_idx).write(promoted);
        }
    }

    /// Merges `parent_sep` and all keys/children from `right_ptr` into the back of `left_ptr`.
    ///
    /// # Safety
    /// `left_ptr` and `right_ptr` must be distinct, exclusively accessible branches of the same
    /// height with `left.len + 1 + right.len <= BranchSpec::CAP`.
    pub(crate) unsafe fn merge_from_right<K, V>(
        left_ptr: BranchPtr<K, V>,
        right_ptr: BranchPtr<K, V>,
        parent_sep: K,
    ) {
        debug_assert_ne!(left_ptr, right_ptr);
        // SAFETY: Distinct, exclusively accessible branches.
        unsafe {
            let l_len = Self::len(left_ptr);
            let r_len = Self::len(right_ptr);
            debug_assert!(l_len + 1 + r_len <= BranchSpec::<K, V>::CAP);

            left_ptr.keys_ptr().add(l_len).write(parent_sep);
            if r_len > 0 {
                ptr::copy_nonoverlapping(
                    right_ptr.keys_ptr(),
                    left_ptr.keys_ptr().add(l_len + 1),
                    r_len,
                );
            }
            ptr::copy_nonoverlapping(
                right_ptr.children_ptr(),
                left_ptr.children_ptr().add(l_len + 1),
                r_len + 1,
            );

            let new_len = l_len + 1 + r_len;
            (*left_ptr.hdr_ptr()).len = new_len as u16;
            (*right_ptr.hdr_ptr()).len = 0;

            Self::sync_children_parents(left_ptr, l_len + 1, new_len + 1);
        }
    }
}
