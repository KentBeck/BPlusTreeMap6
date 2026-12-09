import BPlusTree.Tree

/-!
# Intra-Node Search, Tree Lookup, and `ChildPath` Descent Verification

Models `src/search.rs`:
- `searchLeafIdx`: partition point for `< k` in a leaf's key slice.
- `searchBranchChild`: partition point for `≤ k` in a branch's separator slice.
- `Node.get` / `Tree.get`: lookup proved equal to `alistGet t.toList k`.
- `Node.searchWithPath` / `Node.followPath`: verifies that the recorded `ChildPath`
  descent stack accurately tracks every ancestor child index down to the target leaf.
-/

namespace BPlusTree

section Search

variable {K V : Type} [LinOrd K]

/-- Partition point for `< k` in a sorted leaf entry list (matches `search_leaf_keys`). -/
def searchLeafIdx (entries : List (K × V)) (k : K) : Nat :=
  match entries with
  | [] => 0
  | p :: ps => if p.1 < k then 1 + searchLeafIdx ps k else 0

/-- Partition point for `≤ k` in a sorted branch key list (matches `search_branch_child`). -/
def searchBranchChild (keys : List K) (k : K) : Nat :=
  match keys with
  | [] => 0
  | x :: xs => if x ≤ k then 1 + searchBranchChild xs k else 0

theorem searchLeafIdx_le (entries : List (K × V)) (k : K) :
    searchLeafIdx entries k ≤ entries.length := by
  induction entries with
  | nil => simp [searchLeafIdx]
  | cons p ps ih =>
    simp only [searchLeafIdx, List.length_cons]
    split <;> omega

theorem searchLeafIdx_left_lt (entries : List (K × V)) (k : K)
    {j : Nat} (hj : j < searchLeafIdx entries k) :
    (entries[j]'(by have := searchLeafIdx_le entries k; omega)).1 < k := by
  induction entries generalizing j with
  | nil => simp [searchLeafIdx] at hj
  | cons p ps ih =>
    simp only [searchLeafIdx] at hj
    split at hj
    · rename_i hlt
      cases j with
      | zero => exact hlt
      | succ j' => exact ih (by omega)
    · omega

theorem searchLeafIdx_right_ge {entries : List (K × V)} {k : K}
    (hsort : StrictSorted (entries.map Prod.fst))
    {j : Nat} (hj_lo : searchLeafIdx entries k ≤ j) (hj_hi : j < entries.length) :
    k ≤ entries[j].1 := by
  induction entries generalizing j with
  | nil => simp at hj_hi
  | cons p ps ih =>
    simp only [searchLeafIdx] at hj_lo
    by_cases hlt : p.1 < k
    · rw [if_pos hlt] at hj_lo
      cases j with
      | zero => omega
      | succ j' => exact ih hsort.2 (by omega) (by simp at hj_hi; omega)
    · rw [if_neg hlt] at hj_lo
      have hp_ge : k ≤ p.1 := le_of_not_lt hlt
      cases j with
      | zero => exact hp_ge
      | succ j' =>
        have hj' : j' < ps.length := by simp at hj_hi; omega
        have hgt : p.1 < ps[j'].1 := hsort.1 ps[j'].1 (List.mem_map_of_mem (List.getElem_mem hj'))
        exact le_of_lt (lt_of_le_of_lt hp_ge hgt)

/-- Leaf lookup using `searchLeafIdx` (matching `search_leaf_keys` + `val_at`). -/
def leafGet (entries : List (K × V)) (k : K) : Option V :=
  let idx := searchLeafIdx entries k
  match entries[idx]? with
  | some (k', v) => if k = k' then some v else none
  | none => none

theorem leafGet_eq_alistGet {entries : List (K × V)} {k : K}
    (hsort : StrictSorted (entries.map Prod.fst)) :
    leafGet entries k = alistGet entries k := by
  induction entries with
  | nil => rfl
  | cons p ps ih =>
    unfold leafGet
    simp only [searchLeafIdx]
    by_cases hlt : p.1 < k
    · rw [if_pos hlt]
      have hne : k ≠ p.1 := ne_of_gt hlt
      simp only [alistGet, hne, ↓reduceIte]
      have hidx : (p :: ps)[1 + searchLeafIdx ps k]? = ps[searchLeafIdx ps k]? := by
        rw [Nat.add_comm]; rfl
      rw [hidx]
      exact ih hsort.2
    · rw [if_neg hlt]
      simp only [List.getElem?_cons_zero, alistGet]
      by_cases heq : k = p.1
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        have hlt_p : k < p.1 := lt_of_le_of_ne (le_of_not_lt hlt) heq
        symm
        apply alistGet_none_of_not_mem
        intro q hq
        have hp_lt_q : p.1 < q.1 := hsort.1 q.1 (List.mem_map_of_mem hq)
        exact ne_of_gt (LinOrd.lt_trans hlt_p hp_lt_q)

theorem searchBranchChild_le (keys : List K) (k : K) :
    searchBranchChild keys k ≤ keys.length := by
  induction keys with
  | nil => simp [searchBranchChild]
  | cons x xs ih =>
    simp only [searchBranchChild, List.length_cons]
    split <;> omega

theorem searchBranchChild_left_le (keys : List K) (k : K)
    {j : Nat} (hj : j < searchBranchChild keys k) :
    keys[j]'(by have := searchBranchChild_le keys k; omega) ≤ k := by
  induction keys generalizing j with
  | nil => simp [searchBranchChild] at hj
  | cons x xs ih =>
    simp only [searchBranchChild] at hj
    split at hj
    · rename_i hle
      cases j with
      | zero => exact hle
      | succ j' => exact ih (by omega)
    · omega

theorem searchBranchChild_right_gt {keys : List K} {k : K}
    (hsort : StrictSorted keys)
    {j : Nat} (hj_lo : searchBranchChild keys k ≤ j) (hj_hi : j < keys.length) :
    k < keys[j] := by
  induction keys generalizing j with
  | nil => simp at hj_hi
  | cons x xs ih =>
    simp only [searchBranchChild] at hj_lo
    by_cases hle : x ≤ k
    · rw [if_pos hle] at hj_lo
      cases j with
      | zero => omega
      | succ j' => exact ih hsort.2 (by omega) (by simp at hj_hi; omega)
    · rw [if_neg hle] at hj_lo
      have hx_gt : k < x := lt_of_not_le hle
      cases j with
      | zero => exact hx_gt
      | succ j' =>
        have hj' : j' < xs.length := by simp at hj_hi; omega
        exact LinOrd.lt_trans hx_gt (hsort.1 xs[j'] (List.getElem_mem hj'))

/-- Key fence theorem: descending into `idx = searchBranchChild keys k` preserves `InBounds`. -/
theorem searchBranchChild_inBounds {lo hi : Option K} {keys : List K} {k : K}
    (hsort : StrictSorted keys) (hk : InBounds lo hi k) :
    let idx := searchBranchChild keys k
    InBounds (childLo lo keys idx) (childHi hi keys idx) k := by
  dsimp only
  generalize hidx_def : searchBranchChild keys k = idx
  have hle_len : idx ≤ keys.length := hidx_def ▸ searchBranchChild_le keys k
  constructor
  · cases idx with
    | zero => exact hk.1
    | succ i' =>
      have hi'_k : i' < keys.length := by omega
      rw [childLo_succ_lt lo hi'_k]
      exact searchBranchChild_left_le keys k (by omega)
  · by_cases hlt : idx < keys.length
    · rw [childHi_lt hi hlt]
      exact searchBranchChild_right_gt hsort (by omega) hlt
    · have heq : idx = keys.length := by omega
      rw [heq, childHi_end hi keys]
      exact hk.2

set_option linter.unusedVariables false in
/-- Tree lookup descending via `searchBranchChild` and `leafGet` (matches `src/search.rs`). -/
def Node.get : Node K V → K → Option V
  | .leaf entries, k => leafGet entries k
  | .branch keys children, k =>
      let idx := searchBranchChild keys k
      match h : children[idx]? with
      | some c => c.get k
      | none => none
termination_by n => sizeOf n
decreasing_by
  have hmem : c ∈ children := List.mem_of_getElem? h
  have hsz : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hmem
  simp [Node.branch.sizeOf_spec]
  omega

def Tree.get (t : Tree K V) (k : K) : Option V :=
  match t.root with
  | none => none
  | some r => r.get k

/-- Functional correctness of `Node.get`: matches `alistGet n.toList k`. -/
theorem Node.get_eq_alistGet {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V} {k : K}
    (hwf : WFNode cfg isRoot h lo hi n) (hk : InBounds lo hi k) :
    n.get k = alistGet n.toList k := by
  induction hwf with
  | @leaf _ _ _ entries _ _ hsort =>
    simp only [Node.get, Node.toList]
    exact leafGet_eq_alistGet hsort.1
  | @branch _ h' _ _ keys children hlen _ _ hsort hch ih =>
    let idx := searchBranchChild keys k
    have hidx_le : idx ≤ keys.length := searchBranchChild_le keys k
    have hidx_c : idx < children.length := by omega
    have hk_child : InBounds (childLo _ keys idx) (childHi _ keys idx) k :=
      searchBranchChild_inBounds hsort.1 hk
    have hget_c : children[idx]? = some children[idx] := List.getElem?_eq_getElem hidx_c
    rw [Node.get]
    split
    · rename_i c hc
      rw [hget_c] at hc
      injection hc with hc_eq
      subst hc_eq
      rw [ih idx hidx_c hk_child]
      have hflat : (Node.branch keys children).toList =
          (children.take idx).flatMap Node.toList ++
          children[idx].toList ++
          (children.drop (idx + 1)).flatMap Node.toList := by
        simpa [Node.toList] using flatMap_split_at hidx_c
      rw [hflat]
      have ⟨hleft_lt, hright_gt⟩ := branch_entries_around_child hlen hsort hch hidx_c hk_child
      rw [alistGet_append_left (fun p hp => ne_of_gt (hright_gt p hp))]
      rw [alistGet_append_right (fun p hp => ne_of_lt (hleft_lt p hp))]
    · rename_i hnone
      rw [hget_c] at hnone
      simp at hnone

/-- Functional correctness of `Tree.get`: matches `alistGet t.toList k`. -/
theorem Tree.get_eq_alistGet {cfg : Config} {t : Tree K V} (hwf : t.WF cfg) (k : K) :
    t.get k = alistGet t.toList k := by
  unfold Tree.WF at hwf
  unfold Tree.get Tree.toList
  cases hroot : t.root with
  | none => rfl
  | some r =>
    rw [hroot] at hwf
    rcases hwf with ⟨h, hr⟩
    exact Node.get_eq_alistGet hr ⟨trivial, trivial⟩

/-! ## `ChildPath` Descent Verification -/

set_option linter.unusedVariables false in
/-- Exact model of `search_leaf_with_path` returning `(leaf_entries, slot_idx, path)`. -/
def Node.searchWithPath : Node K V → K → Option (List (K × V) × Nat × List Nat)
  | .leaf entries, k => some (entries, searchLeafIdx entries k, [])
  | .branch keys children, k =>
      let idx := searchBranchChild keys k
      match h : children[idx]? with
      | some c =>
          match c.searchWithPath k with
          | some (es, slot, path) => some (es, slot, idx :: path)
          | none => none
      | none => none
termination_by n => sizeOf n
decreasing_by
  have hmem : c ∈ children := List.mem_of_getElem? h
  have hsz : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hmem
  simp [Node.branch.sizeOf_spec]
  omega

set_option linter.unusedVariables false in
/-- Follow a `ChildPath` from a node down to the referenced node. -/
def Node.followPath : Node K V → List Nat → Option (Node K V)
  | n, [] => some n
  | .leaf _, _ :: _ => none
  | .branch _ children, idx :: rest =>
      match h : children[idx]? with
      | some c => c.followPath rest
      | none => none
termination_by n => sizeOf n
decreasing_by
  have hmem : c ∈ children := List.mem_of_getElem? h
  have hsz : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hmem
  simp [Node.branch.sizeOf_spec]
  omega

/-- `searchWithPath` always succeeds on a valid node, records a path of length `h`,
    and following that path reaches the exact returned leaf. -/
theorem Node.searchWithPath_valid {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V} (k : K)
    (hwf : WFNode cfg isRoot h lo hi n) :
    ∃ es slot path,
      n.searchWithPath k = some (es, slot, path) ∧
      path.length = h ∧
      n.followPath path = some (.leaf es) := by
  induction hwf with
  | @leaf _ _ _ entries _ _ _ =>
    refine ⟨entries, searchLeafIdx entries k, [], by simp [Node.searchWithPath], rfl, by simp [Node.followPath]⟩
  | @branch _ h' _ _ keys children hlen _ _ _ _ ih =>
    let idx := searchBranchChild keys k
    have hidx_le : idx ≤ keys.length := searchBranchChild_le keys k
    have hidx_c : idx < children.length := by omega
    have hget_c : children[idx]? = some children[idx] := List.getElem?_eq_getElem hidx_c
    rcases ih idx hidx_c with ⟨es, slot, path, hswp, hplen, hfol⟩
    refine ⟨es, slot, idx :: path, ?_, ?_, ?_⟩
    · rw [Node.searchWithPath]
      split
      · rename_i c hc
        rw [hget_c] at hc
        injection hc with hc_eq
        subst hc_eq
        simp only [hswp]
        rfl
      · rename_i hnone
        rw [hget_c] at hnone
        simp at hnone
    · simp [hplen]
    · rw [Node.followPath]
      split
      · rename_i c hc
        rw [hget_c] at hc
        injection hc with hc_eq
        subst hc_eq
        exact hfol
      · rename_i hnone
        rw [hget_c] at hnone
        simp at hnone

end Search

end BPlusTree
