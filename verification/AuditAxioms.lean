import BPlusTree

-- Axiom audit for all top-level theorems: every theorem must depend only on
-- Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), never `sorryAx`.
#print axioms BPlusTree.Tree.toList_strictSorted
#print axioms BPlusTree.Tree.get_eq_alistGet
#print axioms BPlusTree.Node.searchWithPath_valid
#print axioms BPlusTree.Tree.insert_wf
#print axioms BPlusTree.Tree.insert_toList
#print axioms BPlusTree.Tree.get_insert_self
#print axioms BPlusTree.Tree.get_insert_ne
#print axioms BPlusTree.Tree.remove_wf
#print axioms BPlusTree.Tree.remove_toList
#print axioms BPlusTree.Tree.get_remove_self
#print axioms BPlusTree.Tree.get_remove_ne
#print axioms BPlusTree.Tree.popFirst_spec
#print axioms BPlusTree.Tree.popLast_spec
#print axioms BPlusTree.Tree.joinTrees_spec
#print axioms BPlusTree.Tree.splitOff_spec
#print axioms BPlusTree.Tree.fromList_spec
#print axioms BPlusTree.Tree.range_eq_alistRange
#print axioms BPlusTree.LeafCursor.ofNode_spec
#print axioms BPlusTree.LeafCursor.next_spec
#print axioms BPlusTree.LeafCursor.nextBack_spec
#print axioms BPlusTree.LeafCursor.runOps_eq_listRunOps
