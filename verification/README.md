# Lean 4 Algorithmic Verification of `BPlusTreeMap6`

This directory contains a standalone, zero-dependency Lean 4 (v4.21.0) formalization and
machine-checked proof of the core B+ tree algorithms in `BPlusTreeMap6`.

## Building & Auditing

```bash
cd verification
lake build
lake env lean AuditAxioms.lean
```

No Mathlib or external packages are required; `lake build` compiles from scratch in a few seconds.

## Modules & Proved Theorems

| Module | Rust Counterpart | Key Theorems |
| :--- | :--- | :--- |
| `BPlusTree/Order.lean` | `core::cmp::Ord`, reference map | `LinOrd` laws, `BoundedSorted` split/append/weaken, `AssocList` reference map laws |
| `BPlusTree/Tree.lean` | `src/invariants.rs`, `src/node/raw.rs` | `Config` (`leafCap ≥ 4` even, `branchCap ≥ 4` even), fence-bounded `WFNode`, `Tree.toList_strictSorted`, `leftmostEntry_eq_head?`, `rightmostEntry_eq_getLast?` |
| `BPlusTree/Search.lean` | `src/search.rs` | `Tree.get_eq_alistGet`, `searchBranchChild_inBounds`, `Node.searchWithPath_valid` (`ChildPath` accuracy) |
| `BPlusTree/Insert.lean` | `src/insert.rs`, `LeafNode`/`BranchNode::split_and_insert` | `Tree.insert_wf`, `Tree.insert_toList`, `Tree.get_insert_self`, `Tree.get_insert_ne` |
| `BPlusTree/Remove.lean` | `src/remove.rs`, `UnderflowLeaf`, `BranchUnderflow` | `Tree.remove_wf`, `Tree.remove_toList`, `Tree.get_remove_self`, `Tree.get_remove_ne`, `Tree.popFirst_spec`, `Tree.popLast_spec` (borrow, rotate, merge, root collapse) |
| `BPlusTree/Bulk.lean` | `src/node/bulk.rs` | `Tree.joinTrees_spec` (all heights & underfull roots), `Tree.splitOff_spec`, `BulkBuilder.tryPushSorted_spec`, `BulkBuilder.finish_spec`, `Tree.fromList_spec` |
| `BPlusTree/Range.lean` | `src/range.rs`, `src/node/cursor.rs` | `Tree.range_eq_alistRange` (separator-pruned range scan), `LeafCursor.ofNode_spec`, `next_spec`, `nextBack_spec`, `runOps_eq_listRunOps` |

## Scope & Trust Boundary (Tier 1)

This is a **Tier 1 algorithmic proof**: it verifies that the pure functional algorithms,
occupancy/height/fence invariants, and rebalancing/bulk/cursor state machines are mathematically
sound for every valid `Config` (including `4/4` `small-nodes` and `32/256` production sizing)
and every strict linear order `LinOrd K`. It does **not** formally verify the Rust-to-Lean
correspondence or the `unsafe` raw-pointer memory layouts in `src/node/raw.rs`, which are
validated separately via Miri and the Rust test suite.
