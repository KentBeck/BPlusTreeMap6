import BPlusTree.Remove

/-!
# Bulk Operations Verification (`joinTrees`, `splitOff`, `BulkBuilder`)

Models `src/node/bulk.rs`:
1. **`joinTrees`**: O(log N) join of two key-disjoint trees of arbitrary heights,
   including underfull root handling via `rebalanceLeafPair` / `rebalanceBranchPair`,
   merging, and upward split propagation (`branchInsertSplit`).
   Proves `Tree.joinTrees_wf` and `Tree.joinTrees_toList`.
2. **`splitOff`**: O(log N) spine split (`searchBranchChild`, leaf split at `searchLeafIdx`,
   `buildBranchPiece`, and bottom-up `joinTrees` accumulation).
   Proves `Tree.splitOff_wf` and `Tree.splitOff_toList`.
3. **`BulkBuilder`**: O(N) streaming ascending bulk builder packing leaves to 100% fill
   (`leafCap`), splitting full branches via `splitBranchArrays`, and rebalancing the final
   rightmost leaf in `finish` (formally proving that `prev_leaf` and `last_leaf` always
   share the same parent and `prev_leaf` is full).
   Proves `bulkBuild_wf` and `bulkBuild_toList`.
-/

namespace BPlusTree

section Bulk

variable {K V : Type} [LinOrd K]

/-! ## Part 1: Pair Rebalancing and `joinTrees` -/

/-- Evenly rebalance two adjacent leaves whose combined length exceeds `cfg.leafCap`.
    Models `rebalance_leaf_pair` in `src/node/bulk.rs`. -/
def rebalanceLeafPair (l r : List (K × V)) : InsertRes K V :=
  let all := l ++ r
  let targetLeft := all.length / 2
  let left' := all.take targetLeft
  let right' := all.drop targetLeft
  match right' with
  | (sep, _) :: _ => .split (.leaf left') sep (.leaf right')
  | [] => .same (.leaf all)

theorem rebalanceLeafPair_spec {cfg : Config} {lo hi : Option K} {sep : K}
    {l r : List (K × V)}
    (hgt : cfg.leafCap < l.length + r.length)
    (hl_max : l.length ≤ cfg.leafCap) (hr_max : r.length ≤ cfg.leafCap)
    (hsep : InBounds lo hi sep)
    (hl_sort : BoundedSorted lo (some sep) (l.map Prod.fst))
    (hr_sort : BoundedSorted (some sep) hi (r.map Prod.fst)) :
    (rebalanceLeafPair l r).WF cfg false 0 lo hi ∧
    (rebalanceLeafPair l r).toList = l ++ r := by
  unfold rebalanceLeafPair
  have htwo := cfg.two_mul_leafMin
  have hge2 := cfg.leafMin_ge_two
  let all := l ++ r
  have hall_len : all.length = l.length + r.length := List.length_append
  let targetLeft := all.length / 2
  have htl_lo : cfg.leafMin ≤ targetLeft := by omega
  have htl_hi : targetLeft ≤ cfg.leafCap := by omega
  have htr_lo : cfg.leafMin ≤ all.length - targetLeft := by omega
  have htr_hi : all.length - targetLeft ≤ cfg.leafCap := by omega
  have htl_lt : targetLeft < all.length := by omega
  have hmerge := leaf_merge_sorted hl_sort hr_sort hsep
  have hdrop_eq : all.drop targetLeft = all[targetLeft]'htl_lt :: all.drop (targetLeft + 1) :=
    List.drop_eq_getElem_cons htl_lt
  dsimp only
  cases hright : all.drop targetLeft with
  | nil =>
    have := congrArg List.length hright
    simp at this
    omega
  | cons head tail =>
    have hhead : head = all[targetLeft]'htl_lt := by
      rw [hdrop_eq] at hright
      exact (List.cons.inj hright).1.symm
    have hsep_eq : head.1 = (all.map Prod.fst)[targetLeft]'(by simp; omega) := by
      rw [List.getElem_map, hhead]
    have hsep_in : InBounds lo hi head.1 := by
      rw [hsep_eq]; exact hmerge.2 _ (List.getElem_mem _)
    have hl_len' : (all.take targetLeft).length = targetLeft := by simp; omega
    have hr_len' : (head :: tail).length = all.length - targetLeft := by
      rw [← hright]; simp
    have hl_sort' : BoundedSorted lo (some head.1) ((all.take targetLeft).map Prod.fst) := by
      rw [List.map_take, hsep_eq]
      exact boundedSorted_take_lt hmerge (by simp; omega)
    have hr_sort' : BoundedSorted (some head.1) hi ((head :: tail).map Prod.fst) := by
      rw [← hright, List.map_drop, hsep_eq]
      exact boundedSorted_drop_ge hmerge (by simp; omega)
    refine ⟨⟨hsep_in,
      WFNode.leaf (by simp only [Bool.false_eq_true, ↓reduceIte]; change cfg.leafMin ≤ (all.take targetLeft).length; omega)
        (by change (all.take targetLeft).length ≤ cfg.leafCap; omega) hl_sort',
      WFNode.leaf (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by omega) hr_sort'⟩, ?_⟩
    simp only [InsertRes.toList, Node.toList]
    rw [← hright, List.take_append_drop]

/-- Evenly rebalance two same-height branches through `sep` when `lks.len + 1 + rks.len > branchCap`.
    Models `rebalance_branch_pair` in `src/node/bulk.rs`. -/
def rebalanceBranchPair (lks : List K) (lcs : List (Node K V)) (sep : K)
    (rks : List K) (rcs : List (Node K V)) : InsertRes K V :=
  let allK := lks ++ sep :: rks
  let allC := lcs ++ rcs
  let m := (allK.length - 1) / 2
  match allK[m]? with
  | some newSep =>
      .split (.branch (allK.take m) (allC.take (m + 1)))
             newSep
             (.branch (allK.drop (m + 1)) (allC.drop (m + 1)))
  | none => .same (.branch allK allC)

theorem rebalanceBranchPair_spec {cfg : Config} {h : Nat} {lo hi : Option K} {sep : K}
    {lks rks : List K} {lcs rcs : List (Node K V)}
    (hl_len : lks.length + 1 = lcs.length) (hr_len : rks.length + 1 = rcs.length)
    (hgt : cfg.branchCap < lks.length + 1 + rks.length)
    (hl_max : lks.length ≤ cfg.branchCap) (hr_max : rks.length ≤ cfg.branchCap)
    (hsep : InBounds lo hi sep)
    (hl_sort : BoundedSorted lo (some sep) lks)
    (hr_sort : BoundedSorted (some sep) hi rks)
    (hl_ch : ∀ i (hi_c : i < lcs.length),
      WFNode cfg false h (childLo lo lks i) (childHi (some sep) lks i) lcs[i])
    (hr_ch : ∀ i (hi_c : i < rcs.length),
      WFNode cfg false h (childLo (some sep) rks i) (childHi hi rks i) rcs[i]) :
    (rebalanceBranchPair lks lcs sep rks rcs).WF cfg false (h + 1) lo hi ∧
    (rebalanceBranchPair lks lcs sep rks rcs).toList =
      lcs.flatMap Node.toList ++ rcs.flatMap Node.toList := by
  unfold rebalanceBranchPair
  have htwo := cfg.two_mul_branchMin
  have hge2 := cfg.branchMin_ge_two
  have ⟨hclen, hcsort, hcch⟩ :=
    branch_combine_pair_wf hl_len hr_len hsep hl_sort hr_sort hl_ch hr_ch
  let allK := lks ++ sep :: rks
  let allC := lcs ++ rcs
  have hallK_len : allK.length = lks.length + 1 + rks.length := by simp [allK]; omega
  let m := (allK.length - 1) / 2
  have hm_lt : m < allK.length := by omega
  have hm_lo : cfg.branchMin ≤ m := by omega
  have hm_hi : m ≤ cfg.branchCap := by omega
  have hr_lo : cfg.branchMin ≤ allK.length - (m + 1) := by omega
  have hr_hi : allK.length - (m + 1) ≤ cfg.branchCap := by omega
  have hget_m : allK[m]? = some allK[m] := List.getElem?_eq_getElem hm_lt
  dsimp only
  rw [hget_m]
  have hsp := branch_split_at_wf (cfg := cfg) (m := m) hclen hcsort hcch hm_lt hm_lo hm_hi hr_lo hr_hi
  refine ⟨hsp, ?_⟩
  simp only [InsertRes.toList, Node.toList]
  rw [← List.flatMap_append, List.take_append_drop, List.flatMap_append]

/-- Join two same-height nodes `l` (keys `< sep`) and `r` (keys `≥ sep`), allowing either
    root to be underfull (`len ≥ 1`). Models the equal-height and spine-base cases of
    `join_trees` in `src/node/bulk.rs`. -/
def joinSameHeight (cfg : Config) (l : Node K V) (sep : K) (r : Node K V) : InsertRes K V :=
  match l, r with
  | .leaf le, .leaf re =>
      if le.length + re.length ≤ cfg.leafCap then
        .same (.leaf (le ++ re))
      else if le.length < cfg.leafMin ∨ re.length < cfg.leafMin then
        rebalanceLeafPair le re
      else
        .split (.leaf le) sep (.leaf re)
  | .branch lks lcs, .branch rks rcs =>
      if lks.length + 1 + rks.length ≤ cfg.branchCap then
        .same (.branch (lks ++ sep :: rks) (lcs ++ rcs))
      else if lks.length < cfg.branchMin ∨ rks.length < cfg.branchMin then
        rebalanceBranchPair lks lcs sep rks rcs
      else
        .split (.branch lks lcs) sep (.branch rks rcs)
  | _, _ => .same l

theorem joinSameHeight_spec {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {sep : K} {l r : Node K V}
    (hl : WFNode cfg true h lo (some sep) l)
    (hr : WFNode cfg true h (some sep) hi r)
    (hsep : InBounds lo hi sep)
    (hnonroot : isRoot = false → cfg.minAt h ≤ l.nodeLen ∨ cfg.minAt h ≤ r.nodeLen) :
    (joinSameHeight cfg l sep r).WF cfg isRoot h lo hi ∧
    (joinSameHeight cfg l sep r).toList = l.toList ++ r.toList := by
  cases hl with
  | @leaf _ _ _ le hl_min hl_max hl_sort =>
    cases hr with
    | @leaf _ _ _ re hr_min hr_max hr_sort =>
      unfold joinSameHeight
      dsimp only
      by_cases hfit : le.length + re.length ≤ cfg.leafCap
      · rw [if_pos hfit]
        have hmin' : (if isRoot then 1 else cfg.leafMin) ≤ (le ++ re).length := by
          cases isRoot with
          | true => simp at hl_min ⊢; omega
          | false =>
            have hnr := hnonroot rfl
            simp only [Node.nodeLen, Config.minAt] at hnr
            simp at hl_min hr_min ⊢; omega
        refine ⟨WFNode.leaf hmin' (by simp; omega) (leaf_merge_sorted hl_sort hr_sort hsep),
          by simp [InsertRes.toList, Node.toList]⟩
      · rw [if_neg hfit]
        by_cases hunder : le.length < cfg.leafMin ∨ re.length < cfg.leafMin
        · rw [if_pos hunder]
          have hreb := rebalanceLeafPair_spec (cfg := cfg) (by omega) hl_max hr_max hsep hl_sort hr_sort
          cases hres : rebalanceLeafPair le re with
          | same n =>
            rw [hres] at hreb
            exact ⟨by cases isRoot; exact hreb.1; exact hreb.1.toRoot, by simpa [Node.toList] using hreb.2⟩
          | split l' s' r' =>
            rw [hres] at hreb
            exact ⟨hreb.1, by simpa [Node.toList] using hreb.2⟩
        · rw [if_neg hunder]
          have h1 : cfg.leafMin ≤ le.length := by omega
          have h2 : cfg.leafMin ≤ re.length := by omega
          refine ⟨⟨hsep,
            WFNode.leaf (by simp; omega) hl_max hl_sort,
            WFNode.leaf (by simp; omega) hr_max hr_sort⟩,
            by simp [InsertRes.toList, Node.toList]⟩
  | @branch _ h' _ _ lks lcs hl_len hl_min hl_max hl_sort hl_ch =>
    cases hr with
    | @branch _ _ _ _ rks rcs hr_len hr_min hr_max hr_sort hr_ch =>
      unfold joinSameHeight
      dsimp only
      by_cases hfit : lks.length + 1 + rks.length ≤ cfg.branchCap
      · rw [if_pos hfit]
        have ⟨hclen, hcsort, hcch⟩ :=
          branch_combine_pair_wf hl_len hr_len hsep hl_sort hr_sort hl_ch hr_ch
        have hmin' : (if isRoot then 1 else cfg.branchMin) ≤ (lks ++ sep :: rks).length := by
          cases isRoot with
          | true => simp; omega
          | false =>
            have hnr := hnonroot rfl
            simp only [Node.nodeLen, Config.minAt] at hnr
            simp at hl_min hr_min ⊢; omega
        refine ⟨WFNode.branch hclen hmin' (by simp; omega) hcsort hcch,
          by simp [InsertRes.toList, Node.toList, List.flatMap_append]⟩
      · rw [if_neg hfit]
        by_cases hunder : lks.length < cfg.branchMin ∨ rks.length < cfg.branchMin
        · rw [if_pos hunder]
          have hreb := rebalanceBranchPair_spec (cfg := cfg) hl_len hr_len (by omega)
            hl_max hr_max hsep hl_sort hr_sort hl_ch hr_ch
          cases hres : rebalanceBranchPair lks lcs sep rks rcs with
          | same n =>
            rw [hres] at hreb
            exact ⟨by cases isRoot; exact hreb.1; exact hreb.1.toRoot,
              by simpa [Node.toList] using hreb.2⟩
          | split l' s' r' =>
            rw [hres] at hreb
            exact ⟨hreb.1, by simpa [Node.toList] using hreb.2⟩
        · rw [if_neg hunder]
          have h1 : cfg.branchMin ≤ lks.length := by omega
          have h2 : cfg.branchMin ≤ rks.length := by omega
          refine ⟨⟨hsep,
            WFNode.branch hl_len (by simp; omega) hl_max hl_sort hl_ch,
            WFNode.branch hr_len (by simp; omega) hr_max hr_sort hr_ch⟩,
            by simp [InsertRes.toList, Node.toList]⟩

/-- Descend `diff` levels down `l`'s rightmost spine, join with `r` at height `rh`,
    and propagate splits upward. Models the `Ordering::Greater` arm of `join_trees`. -/
def joinRight (cfg : Config) : Nat → Node K V → K → Node K V → InsertRes K V
  | 0, l, sep, r => joinSameHeight cfg l sep r
  | d + 1, .branch keys children, sep, r =>
      let lastIdx := keys.length
      match children[lastIdx]? with
      | some last =>
          match joinRight cfg d last sep r with
          | .same last' => .same (.branch keys (children.set lastIdx last'))
          | .split cL cSep cR => branchInsertSplit cfg keys children lastIdx cL cSep cR
      | none => .same (.branch keys children)
  | _ + 1, .leaf entries, _, _ => .same (.leaf entries)

theorem joinRight_spec {cfg : Config} {isRoot : Bool} {rh : Nat}
    {lo hi : Option K} {sep : K} {l r : Node K V}
    (diff : Nat)
    (hl : WFNode cfg isRoot (rh + diff) lo (some sep) l)
    (hr : WFNode cfg true rh (some sep) hi r)
    (hsep : InBounds lo hi sep)
    (hroot_or : diff = 0 → isRoot = false → cfg.minAt rh ≤ l.nodeLen) :
    (joinRight cfg diff l sep r).WF cfg isRoot (rh + diff) lo hi ∧
    (joinRight cfg diff l sep r).toList = l.toList ++ r.toList := by
  induction diff generalizing isRoot lo l with
  | zero =>
    have hl' : WFNode cfg true rh lo (some sep) l := by
      cases isRoot
      · exact hl.toRoot
      · exact hl
    exact joinSameHeight_spec hl' hr hsep (fun hnr => Or.inl (hroot_or rfl hnr))
  | succ d ih =>
    cases hl with
    | @branch _ _ _ _ keys children hlen hmin hmax hsort hch =>
      let lastIdx := keys.length
      have hlast_c : lastIdx < children.length := by omega
      have hget_last : children[lastIdx]? = some children[lastIdx] :=
        List.getElem?_eq_getElem hlast_c
      have hlast_wf : WFNode cfg false (rh + d) (childLo lo keys lastIdx) (some sep) children[lastIdx] := by
        have h1 := hch lastIdx hlast_c
        simpa [lastIdx, childHi_end] using h1
      have hsep_last : InBounds (childLo lo keys lastIdx) hi sep := by
        constructor
        · have hne_k : 0 < keys.length := by
            cases isRoot <;> simp at hmin
            · have := cfg.branchMin_ge_one; omega
            · omega
          have hsub : lastIdx = (keys.length - 1) + 1 := by omega
          rw [hsub, childLo_succ_lt lo (by omega : keys.length - 1 < keys.length)]
          exact le_of_lt (hsort.2 keys[keys.length - 1] (List.getElem_mem (by omega))).2
        · exact hsep.2
      have hrec := ih hlast_wf hsep_last (fun hd0 _ => by
        subst hd0; simpa using hlast_wf.nodeLen_ge_min)
      -- Widen `keys` and children `0 .. lastIdx - 1` from upper bound `some sep` to `hi`
      have hhi_w : HiLe (some sep) hi := hiLe_of_hiBound hsep.2
      have hsort_w : BoundedSorted lo hi keys := boundedSorted_weaken (loLe_refl lo) hhi_w hsort
      have hch_w : ∀ i (hi_c : i < children.length),
          WFNode cfg false (rh + d) (childLo lo keys i) (childHi hi keys i) children[i] := by
        intro i hi_c
        exact (hch i hi_c).weaken (loLe_refl _) (childHi_weaken hhi_w keys i)
      have hflat_last : (Node.branch keys children).toList =
          (children.take lastIdx).flatMap Node.toList ++ children[lastIdx].toList := by
        have hsp := flatMap_split_at hlast_c
        have hdrop : children.drop (lastIdx + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simpa [Node.toList, hdrop] using hsp
      have hdrop_nil : children.drop (lastIdx + 1) = [] := List.drop_eq_nil_of_le (by omega)
      unfold joinRight
      dsimp only
      rw [hget_last]
      dsimp only
      cases hres : joinRight cfg d children[lastIdx] sep r with
      | same last' =>
        rw [hres] at hrec
        rcases hrec with ⟨hl'_wf, hl'_list⟩
        have hch' : ∀ i (hi_c : i < (children.set lastIdx last').length),
            WFNode cfg false (rh + d) (childLo lo keys i) (childHi hi keys i)
              (children.set lastIdx last')[i] := by
          intro i hi_c
          rw [List.length_set] at hi_c
          by_cases heq : i = lastIdx
          · subst i
            rw [List.getElem_set_self, childHi_end]
            exact hl'_wf
          · rw [List.getElem_set_ne (Ne.symm heq)]
            exact hch_w i hi_c
        refine ⟨WFNode.branch (by simp; omega) hmin hmax hsort_w hch', ?_⟩
        rw [hflat_last, List.append_assoc]
        simp only [InsertRes.toList, Node.toList]
        rw [flatMap_set_at hlast_c, hdrop_nil, List.flatMap_nil, List.append_nil]
        simpa [InsertRes.toList] using congrArg
          (fun x => (children.take lastIdx).flatMap Node.toList ++ x) hl'_list
      | split cL cSep cR =>
        rw [hres] at hrec
        rcases hrec with ⟨⟨hcSep, hcL, hcR⟩, hlr_list⟩
        have hbis := branchInsertSplit_spec (cfg := cfg) (isRoot := isRoot) (h := rh + d)
          (lo := lo) (hi := hi) hlen hmin hmax hsort_w hch_w hlast_c
          (by simpa [lastIdx, childHi_end] using hcSep) hcL
          (by simpa [lastIdx, childHi_end] using hcR)
        refine ⟨hbis.1, ?_⟩
        rw [hbis.2, hdrop_nil, List.flatMap_nil, List.append_nil, hflat_last, List.append_assoc]
        simpa [InsertRes.toList] using congrArg
          (fun x => (children.take lastIdx).flatMap Node.toList ++ x) hlr_list

/-- Descend `diff` levels down `r`'s leftmost spine, join `l` at height `lh`,
    and propagate splits upward. Models the `Ordering::Less` arm of `join_trees`. -/
def joinLeft (cfg : Config) : Nat → Node K V → K → Node K V → InsertRes K V
  | 0, l, sep, r => joinSameHeight cfg l sep r
  | d + 1, l, sep, .branch keys children =>
      match children[0]? with
      | some first =>
          match joinLeft cfg d l sep first with
          | .same first' => .same (.branch keys (children.set 0 first'))
          | .split cL cSep cR => branchInsertSplit cfg keys children 0 cL cSep cR
      | none => .same (.branch keys children)
  | _ + 1, _, _, .leaf entries => .same (.leaf entries)

theorem joinLeft_spec {cfg : Config} {isRoot : Bool} {lh : Nat}
    {lo hi : Option K} {sep : K} {l r : Node K V}
    (diff : Nat)
    (hl : WFNode cfg true lh lo (some sep) l)
    (hr : WFNode cfg isRoot (lh + diff) (some sep) hi r)
    (hsep : InBounds lo hi sep)
    (hroot_or : diff = 0 → isRoot = false → cfg.minAt lh ≤ r.nodeLen) :
    (joinLeft cfg diff l sep r).WF cfg isRoot (lh + diff) lo hi ∧
    (joinLeft cfg diff l sep r).toList = l.toList ++ r.toList := by
  induction diff generalizing isRoot hi r with
  | zero =>
    have hr' : WFNode cfg true lh (some sep) hi r := by
      cases isRoot
      · exact hr.toRoot
      · exact hr
    exact joinSameHeight_spec hl hr' hsep (fun hnr => Or.inr (hroot_or rfl hnr))
  | succ d ih =>
    cases hr with
    | @branch _ _ _ _ keys children hlen hmin hmax hsort hch =>
      have h0_c : 0 < children.length := by omega
      have hget_0 : children[0]? = some children[0] := List.getElem?_eq_getElem h0_c
      have h0_wf : WFNode cfg false (lh + d) (some sep) (childHi hi keys 0) children[0] := by
        have h1 := hch 0 h0_c
        simpa [childLo_zero] using h1
      have h0_k : 0 < keys.length := by
        cases isRoot <;> simp at hmin
        · have := cfg.branchMin_ge_one; omega
        · omega
      have hsep_0 : InBounds lo (childHi hi keys 0) sep := by
        constructor
        · exact hsep.1
        · rw [childHi_lt hi h0_k]
          exact strictLo_of_wfNode_hi (by simpa [childHi_lt hi h0_k] using h0_wf) sep rfl
      have hrec := ih h0_wf hsep_0 (fun hd0 _ => by
        subst hd0; simpa using h0_wf.nodeLen_ge_min)
      have hlo_w : LoLe lo (some sep) := loLe_of_loBound hsep.1
      have hsort_w : BoundedSorted lo hi keys := boundedSorted_weaken hlo_w (hiLe_refl hi) hsort
      have hch_w : ∀ i (hi_c : i < children.length),
          WFNode cfg false (lh + d) (childLo lo keys i) (childHi hi keys i) children[i] := by
        intro i hi_c
        exact (hch i hi_c).weaken (childLo_weaken hlo_w keys i) (hiLe_refl _)
      have hflat_0 : (Node.branch keys children).toList =
          children[0].toList ++ (children.drop 1).flatMap Node.toList := by
        simpa [Node.toList] using flatMap_split_at h0_c
      unfold joinLeft
      rw [hget_0]
      dsimp only
      cases hres : joinLeft cfg d l sep children[0] with
      | same first' =>
        rw [hres] at hrec
        rcases hrec with ⟨hf'_wf, hf'_list⟩
        have hch' : ∀ i (hi_c : i < (children.set 0 first').length),
            WFNode cfg false (lh + d) (childLo lo keys i) (childHi hi keys i)
              (children.set 0 first')[i] := by
          intro i hi_c
          rw [List.length_set] at hi_c
          cases i with
          | zero =>
            rw [List.getElem_set_self, childLo_zero]
            exact hf'_wf
          | succ i' =>
            rw [List.getElem_set_ne (by omega)]
            exact hch_w (i' + 1) hi_c
        refine ⟨WFNode.branch (by simp; omega) hmin hmax hsort_w hch', ?_⟩
        rw [hflat_0, ← List.append_assoc]
        simp only [InsertRes.toList, Node.toList]
        rw [flatMap_set_at h0_c, List.take_zero, List.flatMap_nil, List.nil_append]
        simpa [InsertRes.toList] using congrArg
          (fun x => x ++ (children.drop 1).flatMap Node.toList) hf'_list
      | split cL cSep cR =>
        rw [hres] at hrec
        rcases hrec with ⟨⟨hcSep, hcL, hcR⟩, hlr_list⟩
        have hbis := branchInsertSplit_spec (cfg := cfg) (isRoot := isRoot) (h := lh + d)
          (lo := lo) (hi := hi) hlen hmin hmax hsort_w hch_w h0_c
          (by simpa [childLo_zero] using hcSep)
          (by simpa [childLo_zero] using hcL) hcR
        refine ⟨hbis.1, ?_⟩
        rw [hbis.2, List.take_zero, List.flatMap_nil, List.nil_append, hflat_0, ← List.append_assoc]
        simpa [InsertRes.toList] using congrArg
          (fun x => x ++ (children.drop 1).flatMap Node.toList) hlr_list

/-- Wrap an `InsertRes` at root level into a `Tree`. -/
def InsertRes.toTree (res : InsertRes K V) : Tree K V :=
  match res with
  | .same r => ⟨some r⟩
  | .split l sep r => ⟨some (.branch [sep] [l, r])⟩

theorem InsertRes.toTree_spec {cfg : Config} {h : Nat} {res : InsertRes K V}
    (hwf : res.WF cfg true h none none) :
    res.toTree.WF cfg ∧ res.toTree.toList = res.toList := by
  cases res with
  | same r =>
    exact ⟨⟨h, hwf⟩, rfl⟩
  | split l sep r =>
    rcases hwf with ⟨hsep, hl, hr⟩
    refine ⟨⟨h + 1, WFNode.branch rfl (by simp) (by have := cfg.hBranchCap; simp; omega)
      (boundedSorted_singleton hsep) ?_⟩, by simp [InsertRes.toTree, Tree.toList, Node.toList, InsertRes.toList]⟩
    intro j hj
    match j with
    | 0 => exact hl
    | 1 => exact hr
    | _ + 2 => simp at hj; omega

/-- Helper: tighten `WFNode cfg isRoot h none none n` to `[lo, hi)` when all keys in `n.toList`
    satisfy `lo ≤ k < hi`? Actually we need separators too! For `joinTrees`, we only ever need
    tightening `none` to `some sep` when every key in `l` is `< sep` (for `l`), and every key
    in `r` is `≥ sep` (for `r`)! Let's prove that directly! -/
private theorem WFNode.tighten_hi_aux {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V} {u : K}
    (hwf : WFNode cfg isRoot h lo hi n) (hhi : hi = none)
    (hall : ∀ p ∈ n.toList, p.1 < u) :
    WFNode cfg isRoot h lo (some u) n := by
  induction hwf with
  | @leaf isRoot' lo' _ entries hmin hmax hsort =>
    subst hhi
    refine WFNode.leaf hmin hmax ⟨hsort.1, ?_⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact ⟨(hsort.2 p.1 (List.mem_map_of_mem hp)).1, hall p (by simpa [Node.toList] using hp)⟩
  | @branch isRoot' h' lo' _ keys children hlen hmin hmax hsort hch ih =>
    subst hhi
    have hkeys_lt : ∀ x ∈ keys, x < u := by
      intro x hx
      rcases List.getElem_of_mem hx with ⟨i, hi_k, rfl⟩
      have hi1_c : i + 1 < children.length := by omega
      have hne := (hch (i + 1) hi1_c).toList_nonempty
      cases hcl : children[i + 1].toList with
      | nil => exact absurd hcl hne
      | cons p ps =>
        have hp_c : p ∈ children[i + 1].toList := by rw [hcl]; simp
        have hp_lo : LoBound (childLo lo' keys (i + 1)) p.1 :=
          ((hch (i + 1) hi1_c).toList_boundedSorted.2 p.1 (List.mem_map_of_mem hp_c)).1
        rw [childLo_succ_lt lo' hi_k] at hp_lo
        have hp_all : p ∈ (Node.branch keys children).toList := by
          simp only [Node.toList, List.mem_flatMap]
          exact ⟨children[i + 1], List.getElem_mem hi1_c, hp_c⟩
        exact lt_of_le_of_lt hp_lo (hall p hp_all)
    refine WFNode.branch hlen hmin hmax ⟨hsort.1, fun x hx => ⟨(hsort.2 x hx).1, hkeys_lt x hx⟩⟩ ?_
    intro i hi_c
    by_cases hi_k : i < keys.length
    · have hhi_eq : childHi (some u) keys i = childHi none keys i := by
        rw [childHi_lt (some u) hi_k, childHi_lt none hi_k]
      rw [hhi_eq]
      exact hch i hi_c
    · have heq : i = keys.length := by omega
      subst i
      rw [childHi_end]
      have hlast_all : ∀ p ∈ children[keys.length].toList, p.1 < u := by
        intro p hp
        apply hall p
        simp only [Node.toList, List.mem_flatMap]
        exact ⟨children[keys.length], List.getElem_mem hi_c, hp⟩
      exact ih keys.length hi_c (childHi_end none keys) hlast_all

theorem WFNode.tighten_hi {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo : Option K} {n : Node K V} {u : K}
    (hwf : WFNode cfg isRoot h lo none n)
    (hall : ∀ p ∈ n.toList, p.1 < u) :
    WFNode cfg isRoot h lo (some u) n :=
  WFNode.tighten_hi_aux hwf rfl hall

private theorem WFNode.tighten_lo_aux {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V} {l : K}
    (hwf : WFNode cfg isRoot h lo hi n) (hlo : lo = none)
    (hall : ∀ p ∈ n.toList, l ≤ p.1) :
    WFNode cfg isRoot h (some l) hi n := by
  induction hwf with
  | @leaf isRoot' _ hi' entries hmin hmax hsort =>
    subst hlo
    refine WFNode.leaf hmin hmax ⟨hsort.1, ?_⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact ⟨hall p (by simpa [Node.toList] using hp), (hsort.2 p.1 (List.mem_map_of_mem hp)).2⟩
  | @branch isRoot' h' _ hi' keys children hlen hmin hmax hsort hch ih =>
    subst hlo
    have hkeys_ge : ∀ x ∈ keys, l ≤ x := by
      intro x hx
      rcases List.getElem_of_mem hx with ⟨i, hi_k, rfl⟩
      have hi_c : i < children.length := by omega
      have hne := (hch i hi_c).toList_nonempty
      cases hcl : children[i].toList with
      | nil => exact absurd hcl hne
      | cons p ps =>
        have hp_c : p ∈ children[i].toList := by rw [hcl]; simp
        have hp_hi : HiBound (childHi hi' keys i) p.1 :=
          ((hch i hi_c).toList_boundedSorted.2 p.1 (List.mem_map_of_mem hp_c)).2
        rw [childHi_lt hi' hi_k] at hp_hi
        have hp_all : p ∈ (Node.branch keys children).toList := by
          simp only [Node.toList, List.mem_flatMap]
          exact ⟨children[i], List.getElem_mem hi_c, hp_c⟩
        exact le_of_lt (lt_of_le_of_lt (hall p hp_all) hp_hi)
    refine WFNode.branch hlen hmin hmax ⟨hsort.1, fun x hx => ⟨hkeys_ge x hx, (hsort.2 x hx).2⟩⟩ ?_
    intro i hi_c
    cases i with
    | zero =>
      rw [childLo_zero]
      have h0_all : ∀ p ∈ children[0].toList, l ≤ p.1 := by
        intro p hp
        apply hall p
        simp only [Node.toList, List.mem_flatMap]
        exact ⟨children[0], List.getElem_mem hi_c, hp⟩
      exact ih 0 hi_c rfl h0_all
    | succ i' =>
      have hlo_eq : childLo (some l) keys (i' + 1) = childLo none keys (i' + 1) := rfl
      rw [hlo_eq]
      exact hch (i' + 1) hi_c

theorem WFNode.tighten_lo {cfg : Config} {isRoot : Bool} {h : Nat}
    {hi : Option K} {n : Node K V} {l : K}
    (hwf : WFNode cfg isRoot h none hi n)
    (hall : ∀ p ∈ n.toList, l ≤ p.1) :
    WFNode cfg isRoot h (some l) hi n :=
  WFNode.tighten_lo_aux hwf rfl hall

/-- Top-level O(log N) `Tree.joinTrees` matching `join_trees` in `src/node/bulk.rs`. -/
def Tree.joinTrees (cfg : Config) (left right : Tree K V) : Tree K V :=
  match left.root, right.root with
  | none, _ => right
  | _, none => left
  | some lr, some rr =>
      match rr.leftmostEntry with
      | none => left
      | some (sep, _) =>
          let lh := lr.height
          let rh := rr.height
          if lh = rh then
            (joinSameHeight cfg lr sep rr).toTree
          else if lh > rh then
            (joinRight cfg (lh - rh) lr sep rr).toTree
          else
            (joinLeft cfg (rh - lh) lr sep rr).toTree

/-- Main `joinTrees` theorem: joining any two valid key-disjoint trees preserves `Tree.WF`
    and concatenates their entry lists (`toList`). -/
theorem Tree.joinTrees_spec {cfg : Config} {left right : Tree K V}
    (hl : left.WF cfg) (hr : right.WF cfg)
    (hdisj : ∀ p ∈ left.toList, ∀ q ∈ right.toList, p.1 < q.1) :
    (Tree.joinTrees cfg left right).WF cfg ∧
    (Tree.joinTrees cfg left right).toList = left.toList ++ right.toList := by
  unfold Tree.joinTrees
  cases hlr : left.root with
  | none =>
    simp only [Tree.toList, hlr, List.nil_append]
    exact ⟨hr, by simp [Tree.toList]⟩
  | some lr =>
    cases hrr : right.root with
    | none =>
      simp only [Tree.toList, hrr, List.append_nil]
      exact ⟨hl, by simp [Tree.toList]⟩
    | some rr =>
      have hlr_wf : ∃ lh, WFNode cfg true lh none none lr := by
        unfold Tree.WF at hl; rwa [hlr] at hl
      have hrr_wf : ∃ rh, WFNode cfg true rh none none rr := by
        unfold Tree.WF at hr; rwa [hrr] at hr
      rcases hlr_wf with ⟨lh, hlwf⟩
      rcases hrr_wf with ⟨rh, hrwf⟩
      have hhead := hrwf.leftmostEntry_eq_head?
      have hrne := hrwf.toList_nonempty
      cases hrlist : rr.toList with
      | nil => exact absurd hrlist hrne
      | cons head tail =>
        rw [hrlist, List.head?_cons] at hhead
        dsimp only
        rw [hhead]
        dsimp only
        rw [hlwf.height_eq, hrwf.height_eq]
        let sep := head.1
        have hl_lt : ∀ p ∈ lr.toList, p.1 < sep := by
          intro p hp
          apply hdisj p (by simpa [Tree.toList, hlr] using hp) head
          simp [Tree.toList, hrr, hrlist]
        have hr_ge : ∀ q ∈ rr.toList, sep ≤ q.1 := by
          intro q hq
          have hss := hrwf.toList_boundedSorted.1
          rw [hrlist] at hq hss
          rcases List.mem_cons.mp hq with rfl | hq
          · exact le_refl _
          · exact le_of_lt (hss.1 q.1 (List.mem_map_of_mem hq))
        have hlwf' : WFNode cfg true lh none (some sep) lr := hlwf.tighten_hi hl_lt
        have hrwf' : WFNode cfg true rh (some sep) none rr := hrwf.tighten_lo hr_ge
        have htl_l : left.toList = lr.toList := by simp [Tree.toList, hlr]
        have htl_r : right.toList = rr.toList := by simp [Tree.toList, hrr]
        rw [htl_l, htl_r]
        by_cases heq : lh = rh
        · subst heq
          rw [if_pos rfl]
          have hjs := joinSameHeight_spec (isRoot := true) hlwf' hrwf' ⟨trivial, trivial⟩
            (fun h => nomatch h)
          have htr := InsertRes.toTree_spec hjs.1
          exact ⟨htr.1, htr.2.trans hjs.2⟩
        · rw [if_neg heq]
          by_cases hgt : lh > rh
          · rw [if_pos hgt]
            have hadd : rh + (lh - rh) = lh := by omega
            have hlwf'' : WFNode cfg true (rh + (lh - rh)) none (some sep) lr := by
              rw [hadd]; exact hlwf'
            have hjr := joinRight_spec (lh - rh) hlwf'' hrwf' ⟨trivial, trivial⟩
              (fun _ h => nomatch h)
            have htr := InsertRes.toTree_spec hjr.1
            exact ⟨htr.1, htr.2.trans hjr.2⟩
          · rw [if_neg hgt]
            have hadd : lh + (rh - lh) = rh := by omega
            have hrwf'' : WFNode cfg true (lh + (rh - lh)) (some sep) none rr := by
              rw [hadd]; exact hrwf'
            have hjl := joinLeft_spec (rh - lh) hlwf' hrwf'' ⟨trivial, trivial⟩
              (fun _ h => nomatch h)
            have htr := InsertRes.toTree_spec hjl.1
            exact ⟨htr.1, htr.2.trans hjl.2⟩

/-! ## Part 2: O(log N) Spine `splitOff` (`src/node/bulk.rs`) -/

/-- Builds a valid root piece from `children[startC..=endC]` and `keys[startC..endC]`.
    Unwraps to `children[startC]` when `startC = endC` (matching `build_branch_piece`). -/
def buildBranchPiece (keys : List K) (children : List (Node K V)) (startC endC : Nat) : Tree K V :=
  if startC = endC then
    match children[startC]? with
    | some c => ⟨some c⟩
    | none => Tree.empty
  else
    let numKeys := endC - startC
    let ks := (keys.drop startC).take numKeys
    let cs := (children.drop startC).take (numKeys + 1)
    ⟨some (.branch ks cs)⟩

theorem buildBranchPiece_spec {cfg : Config} {h : Nat} {lo hi : Option K}
    {keys : List K} {children : List (Node K V)} {startC endC : Nat}
    (hlen : keys.length + 1 = children.length)
    (hmax : keys.length ≤ cfg.branchCap)
    (hsort : BoundedSorted lo hi keys)
    (hch : ∀ i (hi_c : i < children.length),
      WFNode cfg false h (childLo lo keys i) (childHi hi keys i) children[i])
    (hord : startC ≤ endC) (hend : endC < children.length) :
    (buildBranchPiece keys children startC endC).WF cfg ∧
    (buildBranchPiece keys children startC endC).toList =
      ((children.drop startC).take (endC - startC + 1)).flatMap Node.toList := by
  unfold buildBranchPiece
  by_cases heq : startC = endC
  · subst heq
    rw [if_pos rfl, List.getElem?_eq_getElem hend]
    have hwf_c : WFNode cfg true h none none children[startC] :=
      ((hch startC hend).weaken (loLe_none _) (hiLe_none _)).toRoot
    refine ⟨⟨h, hwf_c⟩, ?_⟩
    simp only [Tree.toList, Nat.sub_self]
    have h1 : (children.drop startC).take 1 = [children[startC]] := by
      rw [List.drop_eq_getElem_cons hend]; rfl
    rw [h1, List.flatMap_singleton]
  · rw [if_neg heq]
    let numKeys := endC - startC
    let ks := (keys.drop startC).take numKeys
    let cs := (children.drop startC).take (numKeys + 1)
    have hks_len : ks.length = numKeys := by simp [ks, numKeys]; omega
    have hcs_len : cs.length = numKeys + 1 := by simp [cs, numKeys]; omega
    have hks_sort : BoundedSorted none none ks :=
      boundedSorted_weaken (loLe_none _) (hiLe_none _)
        (boundedSorted_take numKeys (boundedSorted_drop startC hsort))
    have hcs_wf : ∀ i (hi_c : i < cs.length),
        WFNode cfg false h (childLo none ks i) (childHi none ks i) cs[i] := by
      intro i hi_c
      have hi_lt : i < numKeys + 1 := by omega
      have hsi_c : startC + i < children.length := by omega
      have hget_c : cs[i] = children[startC + i] := by
        simp only [cs, List.getElem_take, List.getElem_drop]
      rw [hget_c]
      have hlo_w : LoLe (childLo none ks i) (childLo lo keys (startC + i)) := by
        cases i with
        | zero => exact loLe_none _
        | succ i' =>
          have hsi'_k : startC + i' < keys.length := by omega
          have hks_get : ks[i']? = some keys[startC + i'] := by
            simp only [ks]
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_eq_getElem hsi'_k]
          have h1 : startC + (i' + 1) = (startC + i') + 1 := by omega
          rw [childLo_succ, hks_get, h1, childLo_succ_lt lo hsi'_k]
          exact loLe_refl _
      have hhi_w : HiLe (childHi hi keys (startC + i)) (childHi none ks i) := by
        by_cases hi_nk : i < numKeys
        · have hsi_k : startC + i < keys.length := by omega
          have hks_get : ks[i]? = some keys[startC + i] := by
            simp only [ks]
            rw [List.getElem?_take_of_lt hi_nk, List.getElem?_drop, List.getElem?_eq_getElem hsi_k]
          unfold childHi
          rw [hks_get, List.getElem?_eq_getElem hsi_k]
          exact hiLe_refl _
        · have hnone : ks[i]? = none := List.getElem?_eq_none (by omega)
          unfold childHi
          rw [hnone]
          exact hiLe_none _
      exact (hch (startC + i) hsi_c).weaken hlo_w hhi_w
    refine ⟨⟨h + 1, WFNode.branch (by change ks.length + 1 = cs.length; omega)
      (by change (if true then 1 else cfg.branchMin) ≤ ks.length; simp; omega)
      (by change ks.length ≤ cfg.branchCap; omega) hks_sort hcs_wf⟩,
      by simp [Tree.toList, Node.toList, cs, numKeys]⟩

set_option linter.unusedVariables false in
/-- Recursive spine split modeling `split_off_storage` in `src/node/bulk.rs`. -/
def Node.splitOff (cfg : Config) : Node K V → K → Tree K V × Tree K V
  | .leaf entries, k =>
      let idx := searchLeafIdx entries k
      let l := entries.take idx
      let r := entries.drop idx
      (if l.isEmpty then Tree.empty else ⟨some (.leaf l)⟩,
       if r.isEmpty then Tree.empty else ⟨some (.leaf r)⟩)
  | .branch keys children, k =>
      let idx := searchBranchChild keys k
      match hget : children[idx]? with
      | some c =>
          let (leftAcc, rightAcc) := c.splitOff cfg k
          let leftPiece := if idx > 0 then buildBranchPiece keys children 0 (idx - 1) else Tree.empty
          let rightPiece := if idx < keys.length then buildBranchPiece keys children (idx + 1) keys.length else Tree.empty
          (Tree.joinTrees cfg leftPiece leftAcc, Tree.joinTrees cfg rightAcc rightPiece)
      | none => (Tree.empty, Tree.empty)
termination_by n => sizeOf n
decreasing_by
  have hmem : c ∈ children := List.mem_of_getElem? hget
  have hsz : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hmem
  simp [Node.branch.sizeOf_spec]
  omega

/-- Top-level `Tree.splitOff` matching `BPlusTreeMap::split_off`. -/
def Tree.splitOff (cfg : Config) (t : Tree K V) (k : K) : Tree K V × Tree K V :=
  match t.root with
  | none => (Tree.empty, Tree.empty)
  | some r => r.splitOff cfg k

theorem Node.splitOff_spec {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V} {k : K}
    (hwf : WFNode cfg isRoot h lo hi n) (hk : InBounds lo hi k) :
    let (l, r) := n.splitOff cfg k
    l.WF cfg ∧ r.WF cfg ∧ (l.toList, r.toList) = alistSplitOff n.toList k := by
  induction hwf with
  | @leaf isRoot' lo' hi' entries hmin hmax hsort =>
    dsimp only
    rw [Node.splitOff]
    let idx := searchLeafIdx entries k
    have hidx_le : idx ≤ entries.length := searchLeafIdx_le entries k
    let l := entries.take idx
    let r := entries.drop idx
    have hl_lt : ∀ p ∈ l, p.1 < k := by
      intro p hp
      rcases List.getElem_of_mem hp with ⟨j, hj_len, rfl⟩
      rw [List.getElem_take]
      exact searchLeafIdx_left_lt entries k (by simp [l] at hj_len; omega)
    have hr_ge : ∀ p ∈ r, k ≤ p.1 := by
      intro p hp
      rcases List.getElem_of_mem hp with ⟨j, hj_len, rfl⟩
      rw [List.getElem_drop]
      exact searchLeafIdx_right_ge hsort.1 (by omega) (by simp [r] at hj_len; omega)
    have hsplit_eq : (l, r) = alistSplitOff entries k := by
      have htd := (List.take_append_drop idx entries).symm
      rw [htd, alistSplitOff_append, alistSplitOff_all_lt hl_lt, alistSplitOff_all_ge hr_ge]
      simp [l, r]
    have hlwf : (if l.isEmpty then Tree.empty else ⟨some (.leaf l)⟩).WF cfg := by
      cases hl_eq : l with
      | nil => exact trivial
      | cons x xs =>
        have hlen_l : (x :: xs).length ≤ cfg.leafCap := by rw [← hl_eq]; simp [l]; omega
        have hsort_l : BoundedSorted none none ((x :: xs).map Prod.fst) := by
          rw [← hl_eq, List.map_take]
          exact boundedSorted_weaken (loLe_none _) (hiLe_none _) (boundedSorted_take idx hsort)
        exact ⟨0, WFNode.leaf (by simp) hlen_l hsort_l⟩
    have hrwf : (if r.isEmpty then Tree.empty else ⟨some (.leaf r)⟩).WF cfg := by
      cases hr_eq : r with
      | nil => exact trivial
      | cons x xs =>
        have hlen_r : (x :: xs).length ≤ cfg.leafCap := by rw [← hr_eq]; simp [r]; omega
        have hsort_r : BoundedSorted none none ((x :: xs).map Prod.fst) := by
          rw [← hr_eq, List.map_drop]
          exact boundedSorted_weaken (loLe_none _) (hiLe_none _) (boundedSorted_drop idx hsort)
        exact ⟨0, WFNode.leaf (by simp) hlen_r hsort_r⟩
    have hltl : (if l.isEmpty then Tree.empty else ⟨some (.leaf l)⟩).toList = l := by
      cases l <;> simp [Tree.empty, Tree.toList, Node.toList]
    have hrtl : (if r.isEmpty then Tree.empty else ⟨some (.leaf r)⟩).toList = r := by
      cases r <;> simp [Tree.empty, Tree.toList, Node.toList]
    refine ⟨hlwf, hrwf, ?_⟩
    rw [hltl, hrtl]
    simpa [Node.toList] using hsplit_eq
  | @branch isRoot' h' lo' hi' keys children hlen hmin hmax hsort hch ih =>
    dsimp only
    let idx := searchBranchChild keys k
    have hidx_le : idx ≤ keys.length := searchBranchChild_le keys k
    have hidx_c : idx < children.length := by omega
    have hk_child : InBounds (childLo lo' keys idx) (childHi hi' keys idx) k :=
      searchBranchChild_inBounds hsort.1 hk
    have hget_c : children[idx]? = some children[idx] := List.getElem?_eq_getElem hidx_c
    have hih := ih idx hidx_c hk_child
    have ⟨hleft_lt, hright_gt⟩ := branch_entries_around_child hlen hsort hch hidx_c hk_child
    rw [Node.splitOff]
    split
    · rename_i c hc
      rw [hget_c] at hc
      injection hc with hc_eq
      subst hc_eq
      rcases hih with ⟨hla_wf, hra_wf, hacc_split⟩
      let leftAcc := (children[idx].splitOff cfg k).1
      let rightAcc := (children[idx].splitOff cfg k).2
      let leftPiece := if idx > 0 then buildBranchPiece keys children 0 (idx - 1) else Tree.empty
      let rightPiece := if idx < keys.length then buildBranchPiece keys children (idx + 1) keys.length else Tree.empty
      -- Characterize `leftPiece`
      have hlp_wf : leftPiece.WF cfg := by
        dsimp only [leftPiece]
        split
        · exact (buildBranchPiece_spec hlen hmax hsort hch (by omega) (by omega)).1
        · exact trivial
      have hlp_list : leftPiece.toList = (children.take idx).flatMap Node.toList := by
        dsimp only [leftPiece]
        split
        · rename_i hpos
          rw [(buildBranchPiece_spec hlen hmax hsort hch (by omega) (by omega)).2]
          rw [List.drop_zero, show idx - 1 - 0 + 1 = idx by omega]
        · rename_i hnotpos
          have h0 : idx = 0 := by omega
          simp [h0, Tree.empty, Tree.toList]
      -- Characterize `rightPiece`
      have hrp_wf : rightPiece.WF cfg := by
        dsimp only [rightPiece]
        split
        · exact (buildBranchPiece_spec hlen hmax hsort hch (by omega) (by omega)).1
        · exact trivial
      have hrp_list : rightPiece.toList = (children.drop (idx + 1)).flatMap Node.toList := by
        dsimp only [rightPiece]
        split
        · rename_i hlt
          rw [(buildBranchPiece_spec hlen hmax hsort hch (by omega) (by omega)).2]
          have h1 : keys.length - (idx + 1) + 1 = (children.drop (idx + 1)).length := by simp; omega
          rw [h1, List.take_length]
        · rename_i hnotlt
          have hnil : children.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp [hnil, Tree.empty, Tree.toList]
      -- Disjointness for `joinTrees leftPiece leftAcc` and `joinTrees rightAcc rightPiece`
      have hdisj_l : ∀ p ∈ leftPiece.toList, ∀ q ∈ leftAcc.toList, p.1 < q.1 := by
        intro p hp q hq
        rw [hlp_list] at hp
        have hq_c : q ∈ children[idx].toList := by
          have h1 : leftAcc.toList = (alistSplitOff children[idx].toList k).1 :=
            congrArg Prod.fst hacc_split
          rw [h1] at hq
          exact (List.mem_filter.mp hq).1
        cases hidx_eq : idx with
        | zero => simp [hidx_eq] at hp
        | succ i' =>
          have hi'_k : i' < keys.length := by omega
          have hp_lt : p.1 < keys[i'] :=
            branch_left_children_lt hlen hsort hch (by omega) (by omega) p (hidx_eq ▸ hp)
          have hq_c' : q ∈ (children[i' + 1]'(by omega)).toList := by
            have hce : children[i' + 1]'(by omega) = children[idx]'hidx_c := by
              congr 1; exact hidx_eq.symm
            rw [hce]; exact hq_c
          have hq_lo : LoBound (childLo lo' keys (i' + 1)) q.1 :=
            ((hch (i' + 1) (by omega)).toList_boundedSorted.2 q.1
              (List.mem_map_of_mem hq_c')).1
          rw [childLo_succ_lt lo' hi'_k] at hq_lo
          exact lt_of_lt_of_le hp_lt hq_lo
      have hdisj_r : ∀ p ∈ rightAcc.toList, ∀ q ∈ rightPiece.toList, p.1 < q.1 := by
        intro p hp q hq
        rw [hrp_list] at hq
        have hp_c : p ∈ children[idx].toList := by
          have h1 : rightAcc.toList = (alistSplitOff children[idx].toList k).2 :=
            congrArg Prod.snd hacc_split
          rw [h1] at hp
          exact (List.mem_filter.mp hp).1
        by_cases hi_k : idx < keys.length
        · have hp_hi : HiBound (childHi hi' keys idx) p.1 :=
            ((hch idx hidx_c).toList_boundedSorted.2 p.1 (List.mem_map_of_mem hp_c)).2
          rw [childHi_lt hi' hi_k] at hp_hi
          have hq_ge : keys[idx] ≤ q.1 := branch_right_children_ge hlen hsort hch hi_k q hq
          exact lt_of_lt_of_le hp_hi hq_ge
        · have hnil : children.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [hnil] at hq; simp at hq
      have hjl := Tree.joinTrees_spec hlp_wf hla_wf hdisj_l
      have hjr := Tree.joinTrees_spec hra_wf hrp_wf hdisj_r
      refine ⟨hjl.1, hjr.1, ?_⟩
      have hflat : (Node.branch keys children).toList =
          (children.take idx).flatMap Node.toList ++
          children[idx].toList ++
          (children.drop (idx + 1)).flatMap Node.toList := by
        simpa [Node.toList] using flatMap_split_at hidx_c
      rw [hflat, alistSplitOff_append, alistSplitOff_append,
          alistSplitOff_all_lt hleft_lt,
          alistSplitOff_all_ge (fun p hp => le_of_lt (hright_gt p hp))]
      have hf1 : leftAcc.toList = (alistSplitOff children[idx].toList k).1 :=
        congrArg Prod.fst hacc_split
      have hf2 : rightAcc.toList = (alistSplitOff children[idx].toList k).2 :=
        congrArg Prod.snd hacc_split
      apply Prod.ext
      · change (Tree.joinTrees cfg leftPiece leftAcc).toList = _
        rw [hjl.2, hlp_list, hf1]
        simp only [List.append_nil, List.nil_append]
      · change (Tree.joinTrees cfg rightAcc rightPiece).toList = _
        rw [hjr.2, hrp_list, hf2]
        simp only [List.append_nil, List.nil_append]
    · rename_i hnone
      rw [hget_c] at hnone
      simp at hnone

theorem Tree.splitOff_spec {cfg : Config} {t : Tree K V} (hwf : t.WF cfg) (k : K) :
    let (l, r) := t.splitOff cfg k
    l.WF cfg ∧ r.WF cfg ∧ (l.toList, r.toList) = alistSplitOff t.toList k := by
  unfold Tree.WF at hwf
  unfold Tree.splitOff Tree.toList
  cases hroot : t.root with
  | none =>
    exact ⟨trivial, trivial, by simp [Tree.empty, Tree.toList, alistSplitOff]⟩
  | some r =>
    rw [hroot] at hwf
    rcases hwf with ⟨h, hr⟩
    exact Node.splitOff_spec hr ⟨trivial, trivial⟩

/-! ## Part 3: Streaming O(N) `BulkBuilder` (`src/node/bulk.rs`) -/

/-- Structural invariant of an in-progress `BulkBuilder` tree:
    - Every non-rightmost leaf is 100% full (`entries.length = cfg.leafCap`).
    - The rightmost leaf has `1 ≤ entries.length ≤ cfg.leafCap`.
    - Every branch satisfies full `WFNode` occupancy (`1 ≤ len` at root, `branchMin ≤ len`
      at non-root) because branch overflow uses `splitBranchArrays`. -/
inductive BulkWFNode (cfg : Config) :
    Bool → Bool → Nat → Option K → Option K → Node K V → Prop where
  | leaf {isRoot isRightmost : Bool} {lo hi : Option K} {entries : List (K × V)} :
      (if isRightmost then 1 else cfg.leafCap) ≤ entries.length →
      entries.length ≤ cfg.leafCap →
      BoundedSorted lo hi (entries.map Prod.fst) →
      BulkWFNode cfg isRoot isRightmost 0 lo hi (.leaf entries)
  | branch {isRoot isRightmost : Bool} {h : Nat} {lo hi : Option K}
      {keys : List K} {children : List (Node K V)} :
      keys.length + 1 = children.length →
      (if isRoot then 1 else cfg.branchMin) ≤ keys.length →
      keys.length ≤ cfg.branchCap →
      BoundedSorted lo hi keys →
      (∀ i (hi_c : i < children.length),
        BulkWFNode cfg false (isRightmost && decide (i = keys.length)) h
          (childLo lo keys i) (childHi hi keys i) children[i]) →
      BulkWFNode cfg isRoot isRightmost (h + 1) lo hi (.branch keys children)

private theorem BulkWFNode.toWF_of_nonRight_aux {cfg : Config} {isRoot isRm : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V}
    (hb : BulkWFNode cfg isRoot isRm h lo hi n) (hrm : isRm = false) :
    WFNode cfg isRoot h lo hi n := by
  induction hb with
  | @leaf isRoot' _ _ _ entries hmin hmax hsort =>
    subst hrm
    have hle := cfg.leafMin_le_leafCap
    have h1 := cfg.leafMin_ge_one
    refine WFNode.leaf ?_ hmax hsort
    cases isRoot' <;> simp at hmin ⊢ <;> omega
  | @branch isRoot' _ h' _ _ keys children hlen hmin hmax hsort _ ih =>
    subst hrm
    refine WFNode.branch hlen hmin hmax hsort ?_
    intro i hi_c
    exact ih i hi_c rfl

/-- Any non-rightmost `BulkWFNode` already satisfies full `WFNode cfg false`! -/
theorem BulkWFNode.toWF_of_nonRight {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V}
    (hb : BulkWFNode cfg isRoot false h lo hi n) :
    WFNode cfg isRoot h lo hi n :=
  BulkWFNode.toWF_of_nonRight_aux hb rfl

theorem BulkWFNode.weaken {cfg : Config} {isRoot isRightmost : Bool} {h : Nat}
    {lo lo' hi hi' : Option K} {n : Node K V}
    (hlo : LoLe lo' lo) (hhi : HiLe hi hi')
    (hb : BulkWFNode cfg isRoot isRightmost h lo hi n) :
    BulkWFNode cfg isRoot isRightmost h lo' hi' n := by
  induction hb generalizing lo' hi' with
  | leaf hmin hmax hsort =>
    exact BulkWFNode.leaf hmin hmax (boundedSorted_weaken hlo hhi hsort)
  | branch hlen hmin hmax hsort _ ih =>
    refine BulkWFNode.branch hlen hmin hmax (boundedSorted_weaken hlo hhi hsort) ?_
    intro i hi_c
    exact ih i hi_c (childLo_weaken hlo _ i) (childHi_weaken hhi _ i)

theorem BulkWFNode.toList_boundedSorted {cfg : Config} {isRoot isRightmost : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V}
    (hb : BulkWFNode cfg isRoot isRightmost h lo hi n) :
    BoundedSorted lo hi (n.toList.map Prod.fst) := by
  induction hb with
  | leaf _ _ hsort => simpa [Node.toList] using hsort
  | branch hlen _ _ hsort _ ih =>
    simpa [Node.toList] using flatMap_boundedSorted _ _ hlen hsort ih

theorem BulkWFNode.toList_nonempty {cfg : Config} {isRoot isRightmost : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V}
    (hb : BulkWFNode cfg isRoot isRightmost h lo hi n) : n.toList ≠ [] := by
  induction hb with
  | @leaf _ isRm _ _ entries hmin _ _ =>
    have hpos : 0 < entries.length := by
      cases isRm <;> simp at hmin
      · have := cfg.hLeafCap; omega
      · omega
    intro hemp; simp [Node.toList] at hemp; rw [hemp] at hpos; simp at hpos
  | @branch _ _ _ _ _ keys children hlen _ _ _ _ ih =>
    cases children with
    | nil => simp at hlen
    | cons c cs =>
      have hc := ih 0 (by simp)
      simp only [Node.toList, List.flatMap_cons]
      intro hemp; exact hc (List.append_eq_nil_iff.mp hemp).1

/-- Bulk-building push result: same as `InsertRes`, preserving `BulkWFNode` along the right edge! -/
def InsertRes.BulkWF (cfg : Config) (isRoot : Bool) (h : Nat) (lo hi : Option K) :
    InsertRes K V → Prop
  | .same n => BulkWFNode cfg isRoot true h lo hi n
  | .split l sep r =>
      InBounds lo hi sep ∧
      BulkWFNode cfg false false h lo (some sep) l ∧
      BulkWFNode cfg false true h (some sep) hi r

/-- Helper: splitting a `BulkWFNode` branch of length `branchCap + 1` where only the last
    child is `isRightmost = true` yields a non-rightmost left half (`isRightmost = false`)
    and a rightmost right half (`isRightmost = true`). -/
theorem splitBranchArrays_bulk_spec {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {keys' : List K} {children' : List (Node K V)}
    (hlen : keys'.length + 1 = children'.length)
    (hmin : (if isRoot then 1 else cfg.branchMin) ≤ keys'.length)
    (hmax : keys'.length ≤ cfg.branchCap + 1)
    (hsort : BoundedSorted lo hi keys')
    (hch : ∀ j (hj : j < children'.length),
      BulkWFNode cfg false (decide (j = keys'.length)) h
        (childLo lo keys' j) (childHi hi keys' j) children'[j]) :
    (splitBranchArrays cfg keys' children').BulkWF cfg isRoot (h + 1) lo hi ∧
    (splitBranchArrays cfg keys' children').toList = children'.flatMap Node.toList := by
  unfold splitBranchArrays
  by_cases hfit : keys'.length ≤ cfg.branchCap
  · rw [if_pos hfit]
    refine ⟨BulkWFNode.branch hlen hmin hfit hsort (fun j hj => by simpa using hch j hj),
      by simp [InsertRes.toList, Node.toList]⟩
  · rw [if_neg hfit]
    have htwo := cfg.two_mul_branchMin
    have hge2 := cfg.branchMin_ge_two
    have hexact : keys'.length = cfg.branchCap + 1 := by omega
    have hmid_lt : cfg.branchMin < keys'.length := by omega
    have hget_mid : keys'[cfg.branchMin]? = some keys'[cfg.branchMin] :=
      List.getElem?_eq_getElem hmid_lt
    dsimp only
    rw [hget_mid]
    let promoted := keys'[cfg.branchMin]
    have hprom_in : InBounds lo hi promoted := hsort.2 promoted (List.getElem_mem hmid_lt)
    have hl_wf : BulkWFNode cfg false false (h + 1) lo (some promoted)
        (.branch (keys'.take cfg.branchMin) (children'.take (cfg.branchMin + 1))) := by
      refine BulkWFNode.branch (by simp; omega) (by simp; omega) (by simp; omega)
        (boundedSorted_take_lt hsort hmid_lt) ?_
      intro j hj
      have hj_lt : j < cfg.branchMin + 1 := by simp at hj; omega
      have hj_c : j < children'.length := by omega
      have hj_ne : decide (j = keys'.length) = false := by simp; omega
      rw [List.getElem_take]
      have hlo_eq : childLo lo (keys'.take cfg.branchMin) j = childLo lo keys' j := by
        cases j with
        | zero => rfl
        | succ j' => simp only [childLo_succ]; rw [List.getElem?_take_of_lt (by omega)]
      have hhi_eq : childHi (some promoted) (keys'.take cfg.branchMin) j = childHi hi keys' j := by
        unfold childHi
        by_cases hj_m : j < cfg.branchMin
        · rw [List.getElem?_take_of_lt hj_m]; simp [show j < keys'.length by omega]
        · have hjeq : j = cfg.branchMin := by omega
          subst j
          have hnone : (keys'.take cfg.branchMin)[cfg.branchMin]? = none :=
            List.getElem?_eq_none (by simp; omega)
          rw [hnone, hget_mid]
      rw [hlo_eq, hhi_eq]
      simpa [hj_ne] using hch j hj_c
    have hr_wf : BulkWFNode cfg false true (h + 1) (some promoted) hi
        (.branch (keys'.drop (cfg.branchMin + 1)) (children'.drop (cfg.branchMin + 1))) := by
      refine BulkWFNode.branch (by simp; omega) (by simp; omega) (by simp; omega)
        (boundedSorted_drop_succ_gt hsort hmid_lt).1 ?_
      intro j hj
      have hj_c : cfg.branchMin + 1 + j < children'.length := by simp at hj; omega
      rw [List.getElem_drop]
      have hlo_eq : childLo (some promoted) (keys'.drop (cfg.branchMin + 1)) j =
          childLo lo keys' (cfg.branchMin + 1 + j) := by
        cases j with
        | zero => simp only [childLo_zero, Nat.add_zero, childLo_succ_lt lo hmid_lt]; rfl
        | succ j' =>
          have h1 : cfg.branchMin + 1 + (j' + 1) = (cfg.branchMin + 1 + j') + 1 := by omega
          rw [h1, childLo_succ, childLo_succ, List.getElem?_drop]
      have hhi_eq : childHi hi (keys'.drop (cfg.branchMin + 1)) j =
          childHi hi keys' (cfg.branchMin + 1 + j) := by
        unfold childHi; rw [List.getElem?_drop]
      have hdec : (true && decide (j = (keys'.drop (cfg.branchMin + 1)).length)) =
          decide (cfg.branchMin + 1 + j = keys'.length) := by
        simp only [Bool.true_and, List.length_drop]
        by_cases h1 : j = keys'.length - (cfg.branchMin + 1)
        · have h2 : cfg.branchMin + 1 + j = keys'.length := by omega
          rw [decide_eq_true h1, decide_eq_true h2]
        · have h2 : cfg.branchMin + 1 + j ≠ keys'.length := by omega
          rw [decide_eq_false h1, decide_eq_false h2]
      rw [hlo_eq, hhi_eq, hdec]
      exact hch (cfg.branchMin + 1 + j) hj_c
    refine ⟨⟨hprom_in, hl_wf, hr_wf⟩, ?_⟩
    simp only [InsertRes.toList, Node.toList]
    rw [← List.flatMap_append, List.take_append_drop]

set_option linter.unusedVariables false in
/-- Append one entry `(k, v)` with `k ≥ all existing keys` to the rightmost spine of a
    `BulkBuilder` node (packing leaves to 100% fill `leafCap`).
    Models `BulkBuilder::try_push_sorted` + `append_right_child` in `src/node/bulk.rs`. -/
def bulkPushNode (cfg : Config) : Node K V → K → V → InsertRes K V
  | .leaf entries, k, v =>
      match entries.getLast? with
      | some (lastK, _) =>
          if k = lastK then
            .same (.leaf (entries.dropLast ++ [(lastK, v)]))
          else if entries.length < cfg.leafCap then
            .same (.leaf (entries ++ [(k, v)]))
          else
            .split (.leaf entries) k (.leaf [(k, v)])
      | none => .same (.leaf [(k, v)])
  | .branch keys children, k, v =>
      let lastIdx := keys.length
      match hget : children[lastIdx]? with
      | some last =>
          match bulkPushNode cfg last k v with
          | .same last' => .same (.branch keys (children.set lastIdx last'))
          | .split cL cSep cR =>
              let keys' := keys ++ [cSep]
              let children' := children.set lastIdx cL ++ [cR]
              splitBranchArrays cfg keys' children'
      | none => .same (.branch keys children)
termination_by n => sizeOf n
decreasing_by
  have hmem : last ∈ children := List.mem_of_getElem? hget
  have hsz : sizeOf last < sizeOf children := List.sizeOf_lt_of_mem hmem
  simp [Node.branch.sizeOf_spec]
  omega

private theorem bulkPushNode_spec_aux {cfg : Config} {isRoot isRm : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V} {k : K} {v : V}
    (hb : BulkWFNode cfg isRoot isRm h lo hi n)
    (hrm : isRm = true) (hhi : hi = none)
    (hge : ∀ p ∈ n.toList, p.1 ≤ k) :
    (bulkPushNode cfg n k v).BulkWF cfg isRoot h lo none ∧
    (bulkPushNode cfg n k v).toList = alistInsert n.toList k v := by
  induction hb with
  | @leaf isRoot' _ lo' _ entries hmin hmax hsort =>
    subst hrm; subst hhi
    have hne : entries ≠ [] := by
      intro h0; rw [h0] at hmin; simp at hmin
    have hlast_idx : entries.length - 1 < entries.length := by
      cases entries with | nil => exact absurd rfl hne | cons _ _ => simp
    have hgetLast : entries.getLast? = some entries[entries.length - 1] := by
      rw [List.getLast?_eq_getElem?]; simp [hlast_idx]
    let lastP := entries[entries.length - 1]
    have hsplit : entries.dropLast ++ [lastP] = entries := by
      have h1 := list_dropLast_append_getLast hne
      have h2 : entries.getLast hne = lastP := by
        have h3 := List.getLast?_eq_some_getLast hne
        rw [hgetLast] at h3; exact (Option.some.inj h3).symm
      rwa [h2] at h1
    have hlast_le : lastP.1 ≤ k := hge lastP (by simp [Node.toList, lastP])
    have hk_lo : LoBound lo' k := by
      have hlp_lo := (hsort.2 lastP.1 (List.mem_map_of_mem (List.getElem_mem hlast_idx))).1
      exact loLe_of_loBound hlp_lo k hlast_le
    rw [bulkPushNode, hgetLast]
    dsimp only
    simp only [List.get_eq_getElem]
    by_cases heq : k = lastP.1
    · have heq' : k = entries[entries.length - 1].1 := heq
      rw [if_pos heq']
      have halist : alistInsert entries k v = entries.dropLast ++ [(lastP.1, v)] := by
        rw [← hsplit]
        have hlt_dl : ∀ p ∈ entries.dropLast, p.1 < k := by
          intro p hp
          have hss := hsort.1
          rw [← hsplit, List.map_append, strictSorted_append] at hss
          have hlt := hss.2.2 p.1 (List.mem_map_of_mem hp) lastP.1 (by simp)
          exact heq ▸ hlt
        rw [alistInsert_append_right hlt_dl]
        have hnotlt : ¬ (k < lastP.1) := by subst heq; exact LinOrd.lt_irrefl _
        simp only [alistInsert]
        rw [if_neg hnotlt, if_pos heq, List.dropLast_concat]
      have hkeys_eq : (entries.dropLast ++ [(lastP.1, v)]).map Prod.fst = entries.map Prod.fst := by
        have h1 := congrArg (List.map Prod.fst) hsplit
        simpa using h1
      have hlen_eq : (entries.dropLast ++ [(lastP.1, v)]).length = entries.length := by
        have := congrArg List.length hsplit; simp at this ⊢; omega
      refine ⟨BulkWFNode.leaf (by simp) (by change (entries.dropLast ++ [(lastP.1, v)]).length ≤ cfg.leafCap; omega)
        (by rw [hkeys_eq]; exact hsort),
        by simp [InsertRes.toList, Node.toList, halist, lastP]⟩
    · have heq' : ¬ (k = entries[entries.length - 1].1) := heq
      rw [if_neg heq']
      have hlast_lt : lastP.1 < k := lt_of_le_of_ne hlast_le (Ne.symm heq)
      have hall_lt : ∀ p ∈ entries, p.1 < k := by
        intro p hp
        rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩
        have hle := strictSorted_getElem_le hsort.1 (by simp; exact hj)
          (by simp; exact hlast_idx) (by omega)
        simp only [List.getElem_map] at hle
        exact lt_of_le_of_lt hle hlast_lt
      have halist : alistInsert entries k v = entries ++ [(k, v)] := by
        have h1 := alistInsert_append_right (l₁ := entries) (l₂ := []) (v := v) hall_lt
        simpa [alistInsert] using h1
      by_cases hroom : entries.length < cfg.leafCap
      · rw [if_pos hroom]
        have hsort' : BoundedSorted lo' none ((entries ++ [(k, v)]).map Prod.fst) := by
          rw [← halist]; exact alistInsert_boundedSorted (v := v) hsort ⟨hk_lo, trivial⟩
        refine ⟨BulkWFNode.leaf (by simp) (by simp; omega) hsort',
          by simp [InsertRes.toList, Node.toList, halist]⟩
      · rw [if_neg hroom]
        have hfull : entries.length = cfg.leafCap := by omega
        have hl_sort : BoundedSorted lo' (some k) (entries.map Prod.fst) := by
          refine ⟨hsort.1, fun x hx => ?_⟩
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          exact ⟨(hsort.2 p.1 (List.mem_map_of_mem hp)).1, hall_lt p hp⟩
        refine ⟨⟨⟨hk_lo, trivial⟩,
          BulkWFNode.leaf (by simp; omega) hmax hl_sort,
          BulkWFNode.leaf (by simp) (by have := cfg.hLeafCap; simp; omega)
            (boundedSorted_singleton ⟨le_refl k, trivial⟩)⟩,
          by simp [InsertRes.toList, Node.toList, halist]⟩
  | @branch isRoot' _ h' lo' _ keys children hlen hmin hmax hsort hch ih =>
    subst hrm; subst hhi
    let lastIdx := keys.length
    have hlast_c : lastIdx < children.length := by omega
    have hget_last : children[lastIdx]? = some children[lastIdx] :=
      List.getElem?_eq_getElem hlast_c
    have hlast_ge : ∀ p ∈ children[lastIdx].toList, p.1 ≤ k := by
      intro p hp
      apply hge p
      simp only [Node.toList, List.mem_flatMap]
      exact ⟨children[lastIdx], List.getElem_mem hlast_c, hp⟩
    have hrec := ih lastIdx hlast_c (by simp [lastIdx]) (by simp [lastIdx, childHi_end]) hlast_ge
    have hflat_last : (Node.branch keys children).toList =
        (children.take lastIdx).flatMap Node.toList ++ children[lastIdx].toList := by
      have hsp := flatMap_split_at hlast_c
      have hdrop : children.drop (lastIdx + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simpa [Node.toList, hdrop] using hsp
    have hleft_lt : ∀ p ∈ (children.take lastIdx).flatMap Node.toList, p.1 < k := by
      intro p hp
      have hne_k : 0 < keys.length := by
        cases isRoot' <;> simp at hmin
        · have := cfg.branchMin_ge_one; omega
        · omega
      have hlt_key : p.1 < keys[lastIdx - 1]'(by omega) := by
        rw [List.mem_flatMap] at hp
        rcases hp with ⟨c, hc_mem, hp_c⟩
        rcases List.getElem_of_mem hc_mem with ⟨j, hj_len, rfl⟩
        have hj_lt : j < lastIdx := by simp at hj_len; omega
        have hj_c : j < children.length := by omega
        have hj_k : j < keys.length := by omega
        rw [List.getElem_take] at hp_c
        have hp_hi : HiBound (childHi none keys j) p.1 :=
          ((hch j hj_c).toList_boundedSorted.2 p.1 (List.mem_map_of_mem hp_c)).2
        rw [childHi_lt none hj_k] at hp_hi
        have hle := strictSorted_getElem_le hsort.1 hj_k (by omega : lastIdx - 1 < keys.length) (by omega)
        exact lt_of_lt_of_le hp_hi hle
      have hne_last := (hch lastIdx hlast_c).toList_nonempty
      cases hll : children[lastIdx].toList with
      | nil => exact absurd hll hne_last
      | cons q qs =>
        have hq_c : q ∈ children[lastIdx].toList := by rw [hll]; simp
        have hq_lo : LoBound (childLo lo' keys lastIdx) q.1 :=
          ((hch lastIdx hlast_c).toList_boundedSorted.2 q.1 (List.mem_map_of_mem hq_c)).1
        have hsub : lastIdx = (lastIdx - 1) + 1 := by omega
        rw [hsub, childLo_succ_lt lo' (by omega)] at hq_lo
        exact lt_of_lt_of_le (lt_of_lt_of_le hlt_key hq_lo) (hlast_ge q hq_c)
    have hdrop_nil : children.drop (lastIdx + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [bulkPushNode]
    split
    · rename_i last hlast_get
      rw [hget_last] at hlast_get
      injection hlast_get with hl_eq
      subst hl_eq
      cases hres : bulkPushNode cfg children[lastIdx] k v with
    | same last' =>
      rw [hres] at hrec
      rcases hrec with ⟨hl'_wf, hl'_list⟩
      have hch' : ∀ i (hi_c : i < (children.set lastIdx last').length),
          BulkWFNode cfg false (true && decide (i = keys.length)) h'
            (childLo lo' keys i) (childHi none keys i) (children.set lastIdx last')[i] := by
        intro i hi_c
        rw [List.length_set] at hi_c
        by_cases heq : i = lastIdx
        · subst i
          rw [List.getElem_set_self, childHi_end]
          simpa [lastIdx] using hl'_wf
        · rw [List.getElem_set_ne (Ne.symm heq)]
          exact hch i hi_c
      refine ⟨BulkWFNode.branch (by simp; omega) hmin hmax hsort hch', ?_⟩
      rw [hflat_last, alistInsert_append_right hleft_lt]
      simp only [InsertRes.toList, Node.toList]
      rw [flatMap_set_at hlast_c, hdrop_nil, List.flatMap_nil, List.append_nil]
      simpa [InsertRes.toList] using congrArg
        (fun x => (children.take lastIdx).flatMap Node.toList ++ x) hl'_list
    | split cL cSep cR =>
      rw [hres] at hrec
      rcases hrec with ⟨⟨hcSep, hcL, hcR⟩, hlr_list⟩
      let keys' := keys ++ [cSep]
      let children' := children.set lastIdx cL ++ [cR]
      have hstrict : ∀ l, childLo lo' keys lastIdx = some l → l < cSep := by
        intro l hlo_eq
        have hne_cL := hcL.toList_nonempty
        cases hcl : cL.toList with
        | nil => exact absurd hcl hne_cL
        | cons p ps =>
          have hp := hcL.toList_boundedSorted.2 p.1 (by rw [hcl]; simp)
          rw [hlo_eq] at hp
          exact lt_of_le_of_lt hp.1 hp.2
      have hsort' : BoundedSorted lo' none keys' := by
        have h1 := boundedSorted_insert_at (idx := lastIdx) hsort (Nat.le_refl _)
          (by simpa [lastIdx, childHi_end] using hcSep) hstrict
        simpa [keys', lastIdx] using h1
      have hch' : ∀ j (hj : j < children'.length),
          BulkWFNode cfg false (decide (j = keys'.length)) h'
            (childLo lo' keys' j) (childHi none keys' j) children'[j] := by
        intro j hj
        have hlo_eq : childLo lo' keys' j =
            if j ≤ lastIdx then childLo lo' keys j
            else if j = lastIdx + 1 then some cSep
            else childLo lo' keys (j - 1) := by
          have h1 := childLo_insert_at (lo := lo') (keys := keys) (idx := lastIdx) (sep := cSep)
            (Nat.le_refl _) j
          simpa [keys', lastIdx] using h1
        have hhi_eq : childHi none keys' j =
            if j < lastIdx then childHi none keys j
            else if j = lastIdx then some cSep
            else childHi none keys (j - 1) := by
          have h1 := childHi_insert_at (hi := none) (keys := keys) (idx := lastIdx) (sep := cSep)
            (Nat.le_refl _) j
          simpa [keys', lastIdx] using h1
        rw [hlo_eq, hhi_eq]
        have hk'_len : keys'.length = lastIdx + 1 := by simp [keys', lastIdx]
        by_cases hlt : j < lastIdx
        · rw [if_pos (by omega), if_pos hlt]
          have hget : children'[j] = children[j]'(by omega) := by
            simp only [children']
            rw [List.getElem_append_left (by simp; omega), List.getElem_set_ne (by omega)]
          rw [hget]
          have hdec1 : decide (j = keys'.length) = false := by simp [hk'_len]; omega
          have hdec2 : (true && decide (j = keys.length)) = false := by simp; omega
          have horig := hch j (by omega)
          rw [hdec2] at horig
          rwa [hdec1]
        · by_cases heq : j = lastIdx
          · subst j
            rw [if_pos (Nat.le_refl _), if_neg (Nat.lt_irrefl _), if_pos rfl]
            have hget : children'[lastIdx] = cL := by
              simp only [children']
              rw [List.getElem_append_left (by simp; omega), List.getElem_set_self]
            rw [hget]
            have hdec : decide (lastIdx = keys'.length) = false := by simp [hk'_len]
            rwa [hdec]
          · have hj_end : j = lastIdx + 1 := by simp [children'] at hj; omega
            subst j
            rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]
            have hget : children'[lastIdx + 1] = cR := by
              simp only [children']
              rw [List.getElem_append_right (by simp; omega)]
              have hsub : lastIdx + 1 - (children.set lastIdx cL).length = 0 := by simp; omega
              simp only [hsub, List.getElem_cons_zero]
            rw [hget]
            have hdec : decide (lastIdx + 1 = keys'.length) = true := by simp [hk'_len]
            have hsub1 : lastIdx + 1 - 1 = lastIdx := by omega
            rw [hdec, hsub1, childHi_end]
            exact hcR
      have hsp := splitBranchArrays_bulk_spec (cfg := cfg) (isRoot := isRoot') (h := h')
        (lo := lo') (hi := none) (keys' := keys') (children' := children')
        (by simp [keys', children']; omega) (by simp [keys']; omega) (by simp [keys']; omega)
        hsort' hch'
      refine ⟨hsp.1, ?_⟩
      rw [hsp.2, hflat_last, alistInsert_append_right hleft_lt]
      simp only [children', List.flatMap_append, List.flatMap_singleton]
      rw [flatMap_set_at hlast_c, hdrop_nil, List.flatMap_nil, List.append_nil, List.append_assoc]
      simpa [InsertRes.toList] using congrArg
        (fun x => (children.take lastIdx).flatMap Node.toList ++ x) hlr_list
    · rename_i hnone
      rw [hget_last] at hnone
      simp at hnone

theorem bulkPushNode_spec {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo : Option K} {n : Node K V} {k : K} {v : V}
    (hb : BulkWFNode cfg isRoot true h lo none n)
    (hge : ∀ p ∈ n.toList, p.1 ≤ k) :
    (bulkPushNode cfg n k v).BulkWF cfg isRoot h lo none ∧
    (bulkPushNode cfg n k v).toList = alistInsert n.toList k v :=
  bulkPushNode_spec_aux hb rfl rfl hge

/-- Finalize a `BulkWFNode` by rebalancing the rightmost leaf with its left sibling under
    the same height-1 parent if `last_leaf.length < leafMin`.
    Models `BulkBuilder::finish` in `src/node/bulk.rs`. -/
def finishBulkNode (cfg : Config) : Nat → Node K V → Node K V
  | 0, n => n
  | 1, .branch keys children =>
      let lastIdx := keys.length
      let prevIdx := lastIdx - 1
      match children[prevIdx]?, children[lastIdx]? with
      | some (.leaf prevEs), some (.leaf lastEs) =>
          if lastEs.length < cfg.leafMin then
            match rebalanceLeafPair prevEs lastEs with
            | .split l' newSep r' => branchUpdatePair keys children prevIdx l' newSep r'
            | .same _ => .branch keys children
          else
            .branch keys children
      | _, _ => .branch keys children
  | h + 2, .branch keys children =>
      let lastIdx := keys.length
      match children[lastIdx]? with
      | some last => .branch keys (children.set lastIdx (finishBulkNode cfg (h + 1) last))
      | none => .branch keys children
  | _ + 1, .leaf entries => .leaf entries

/-- Theorem: `BulkBuilder::finish` ALWAYS restores full `WFNode` (proving that `prev_leaf`
    and `last_leaf` always share the same parent and `prev_leaf` is 100% full!) without
    changing `toList`! -/
theorem finishBulkNode_spec {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V}
    (hb : BulkWFNode cfg isRoot true h lo hi n)
    (hge1 : h = 0 → isRoot = true) :
    WFNode cfg isRoot h lo hi (finishBulkNode cfg h n) ∧
    (finishBulkNode cfg h n).toList = n.toList := by
  induction h generalizing isRoot lo hi n with
  | zero =>
    cases hb with
    | @leaf _ _ _ _ entries hmin hmax hsort =>
      have hrt := hge1 rfl
      subst hrt
      exact ⟨WFNode.leaf (by simpa using hmin) hmax hsort, rfl⟩
  | succ h' ih =>
    cases hb with
    | @branch _ _ _ _ _ keys children hlen hmin hmax hsort hch =>
      have hkeys_pos : 0 < keys.length := by
        cases isRoot <;> simp at hmin
        · have := cfg.branchMin_ge_one; omega
        · omega
      cases h' with
      | zero =>
        -- Height 1: parent of `prev_leaf` and `last_leaf`!
        let lastIdx := keys.length
        let prevIdx := lastIdx - 1
        have hprev_k : prevIdx < keys.length := by omega
        have hprev_c : prevIdx < children.length := by omega
        have hlast_c : lastIdx < children.length := by omega
        have hprev_wf := hch prevIdx hprev_c
        have hlast_wf := hch lastIdx hlast_c
        have hdec_prev : (true && decide (prevIdx = keys.length)) = false := by simp [prevIdx, lastIdx]; omega
        have hdec_last : (true && decide (lastIdx = keys.length)) = true := by simp [lastIdx]
        rw [hdec_prev] at hprev_wf
        rw [hdec_last] at hlast_wf
        generalize hprev_eq : children[prevIdx] = prevNode at hprev_wf
        generalize hlast_eq : children[lastIdx] = lastNode at hlast_wf
        cases hprev_wf with
        | @leaf _ _ _ _ prevEs hp_min hp_max hp_sort =>
          cases hlast_wf with
          | @leaf _ _ _ _ lastEs hl_min hl_max hl_sort =>
            have hget_prev : children[prevIdx]? = some (.leaf prevEs) := by
              rw [List.getElem?_eq_getElem hprev_c, hprev_eq]
            have hget_last : children[lastIdx]? = some (.leaf lastEs) := by
              rw [List.getElem?_eq_getElem hlast_c, hlast_eq]
            unfold finishBulkNode
            dsimp only
            rw [hget_prev, hget_last]
            dsimp only
            by_cases hunder : lastEs.length < cfg.leafMin
            · rw [if_pos hunder]
              have hp_full : prevEs.length = cfg.leafCap := by simp at hp_min; omega
              have hl_pos : 1 ≤ lastEs.length := by simp at hl_min; omega
              have hsep_in : InBounds (childLo lo keys prevIdx) (childHi hi keys (prevIdx + 1)) keys[prevIdx] := by
                constructor
                · by_cases hp0 : prevIdx = 0
                  · unfold childLo; rw [if_pos hp0]
                    exact (hsort.2 keys[prevIdx] (List.getElem_mem hprev_k)).1
                  · unfold childLo; rw [if_neg hp0, List.getElem?_eq_getElem (by omega)]
                    exact le_of_lt (strictSorted_getElem_lt hsort.1 (by omega) hprev_k (by omega))
                · have heq_end : prevIdx + 1 = keys.length := by omega
                  rw [heq_end, childHi_end]
                  exact (hsort.2 keys[prevIdx] (List.getElem_mem hprev_k)).2
              have hp_hi : childHi hi keys prevIdx = some keys[prevIdx] := childHi_lt hi hprev_k
              have hl_lo : childLo lo keys lastIdx = some keys[prevIdx] := by
                have h1 : lastIdx = prevIdx + 1 := by omega
                rw [h1, childLo_succ_lt lo hprev_k]
              have hl_hi : childHi hi keys lastIdx = childHi hi keys (prevIdx + 1) := by
                congr 1; omega
              rw [hp_hi] at hp_sort
              rw [hl_lo, hl_hi] at hl_sort
              have hreb := rebalanceLeafPair_spec (cfg := cfg) (by omega) hp_max hl_max
                hsep_in hp_sort hl_sort
              cases hres : rebalanceLeafPair prevEs lastEs with
              | same _ =>
                -- Impossible: `rebalanceLeafPair` always splits when `total > leafCap`!
                unfold rebalanceLeafPair at hres
                dsimp only at hres
                have hne_drop : (prevEs ++ lastEs).drop ((prevEs ++ lastEs).length / 2) ≠ [] := by
                  intro h0
                  have := congrArg List.length h0
                  simp at this
                  have := cfg.hLeafCap
                  omega
                cases hd : (prevEs ++ lastEs).drop ((prevEs ++ lastEs).length / 2) with
                | nil => exact absurd hd hne_drop
                | cons _ _ => rw [hd] at hres; simp at hres
              | split l' newSep r' =>
                rw [hres] at hreb
                rcases hreb with ⟨⟨hnewSep, hl', hr'⟩, hlist_eq⟩
                unfold branchUpdatePair
                have hsort' := boundedSorted_set_at hsort hprev_k hnewSep (strictLo_of_wfNode_hi hl')
                have hch' : ∀ i (hi_c : i < ((children.set prevIdx l').set (prevIdx + 1) r').length),
                    WFNode cfg false 0 (childLo lo (keys.set prevIdx newSep) i)
                      (childHi hi (keys.set prevIdx newSep) i)
                      ((children.set prevIdx l').set (prevIdx + 1) r')[i] := by
                  intro i hi_c
                  rw [List.length_set, List.length_set] at hi_c
                  by_cases hip : i = prevIdx
                  · subst i
                    rw [List.getElem_set_ne (by omega), List.getElem_set_self]
                    have hlo_eq : childLo lo (keys.set prevIdx newSep) prevIdx = childLo lo keys prevIdx := by
                      cases prevIdx with
                      | zero => rfl
                      | succ p' => simp only [childLo_succ]; rw [List.getElem?_set_ne (by omega : p' + 1 ≠ p')]
                    have hhi_eq : childHi hi (keys.set prevIdx newSep) prevIdx = some newSep := by
                      unfold childHi; rw [List.getElem?_set_self hprev_k]
                    rw [hlo_eq, hhi_eq]
                    exact hl'
                  · by_cases hip1 : i = prevIdx + 1
                    · subst i
                      rw [List.getElem_set_self]
                      have hlo_eq : childLo lo (keys.set prevIdx newSep) (prevIdx + 1) = some newSep := by
                        simp only [childLo_succ, List.getElem?_set_self hprev_k]
                      have hhi_eq : childHi hi (keys.set prevIdx newSep) (prevIdx + 1) = childHi hi keys (prevIdx + 1) := by
                        unfold childHi; rw [List.getElem?_set_ne (by omega)]
                      rw [hlo_eq, hhi_eq]
                      exact hr'
                    · rw [List.getElem_set_ne (Ne.symm hip1), List.getElem_set_ne (Ne.symm hip)]
                      have hlo_eq : childLo lo (keys.set prevIdx newSep) i = childLo lo keys i := by
                        cases i with
                        | zero => rfl
                        | succ i' => simp only [childLo_succ]; rw [List.getElem?_set_ne (by omega : prevIdx ≠ i')]
                      have hhi_eq : childHi hi (keys.set prevIdx newSep) i = childHi hi keys i := by
                        unfold childHi; rw [List.getElem?_set_ne (by omega)]
                      rw [hlo_eq, hhi_eq]
                      have hdec : (true && decide (i = keys.length)) = false := by simp; omega
                      have hi_b := hch i hi_c
                      rw [hdec] at hi_b
                      exact hi_b.toWF_of_nonRight
                refine ⟨WFNode.branch (by simp; omega) (by simp; omega) (by simp; omega) hsort' hch', ?_⟩
                have hp1_c : prevIdx + 1 < children.length := by omega
                have hdrop2 : children.drop (prevIdx + 2) = [] := List.drop_eq_nil_of_le (by omega)
                have hupd_list : ((children.set prevIdx l').set (prevIdx + 1) r') =
                    children.take prevIdx ++ [l', r'] := by
                  apply List.ext_getElem
                  · simp; omega
                  · intro j hj1 hj2
                    have htk : (children.take prevIdx).length = prevIdx := by simp; omega
                    by_cases hlt : j < prevIdx
                    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                          List.getElem_append_left (by omega), List.getElem_take]
                    · by_cases heq : j = prevIdx
                      · subst j
                        rw [List.getElem_set_ne (by omega), List.getElem_set_self,
                            List.getElem_append_right (by omega)]
                        have hsub : prevIdx - (children.take prevIdx).length = 0 := by omega
                        simp only [hsub, List.getElem_cons_zero]
                      · have hj1' : j = prevIdx + 1 := by simp at hj1; omega
                        subst j
                        rw [List.getElem_set_self, List.getElem_append_right (by omega)]
                        have hsub : prevIdx + 1 - (children.take prevIdx).length = 1 := by omega
                        simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
                simp only [Node.toList]
                rw [hupd_list, List.flatMap_append, List.flatMap_cons, List.flatMap_singleton,
                    flatMap_split_pair hp1_c, hdrop2, List.flatMap_nil, List.append_nil]
                have hp_eq' : children[prevIdx]'(by omega) = .leaf prevEs := hprev_eq
                have hl_eq' : children[prevIdx + 1]'hp1_c = .leaf lastEs := by
                  have h1 : prevIdx + 1 = lastIdx := by omega
                  simp only [h1]; exact hlast_eq
                rw [hp_eq', hl_eq']
                simpa [InsertRes.toList, Node.toList] using congrArg
                  (fun x => (children.take prevIdx).flatMap Node.toList ++ x) hlist_eq
            · rw [if_neg hunder]
              have hch_wf : ∀ i (hi_c : i < children.length),
                  WFNode cfg false 0 (childLo lo keys i) (childHi hi keys i) children[i] := by
                intro i hi_c
                by_cases hi_last : i = lastIdx
                · subst i
                  rw [hlast_eq]
                  exact WFNode.leaf (by simp; omega) hl_max hl_sort
                · have hdec : (true && decide (i = keys.length)) = false := by simp; omega
                  have hi_b := hch i hi_c
                  rw [hdec] at hi_b
                  exact hi_b.toWF_of_nonRight
              exact ⟨WFNode.branch hlen hmin hmax hsort hch_wf, rfl⟩
      | succ h'' =>
        -- Height ≥ 2: recurse down rightmost child `children[lastIdx]`!
        let lastIdx := keys.length
        have hlast_c : lastIdx < children.length := by omega
        have hget_last : children[lastIdx]? = some children[lastIdx] :=
          List.getElem?_eq_getElem hlast_c
        have hlast_b := hch lastIdx hlast_c
        simp only [lastIdx, Bool.true_and, decide_true] at hlast_b
        have hrec := ih hlast_b (fun h => by omega)
        unfold finishBulkNode
        dsimp only
        rw [hget_last]
        have hch' : ∀ i (hi_c : i < (children.set lastIdx (finishBulkNode cfg (h'' + 1) children[lastIdx])).length),
            WFNode cfg false (h'' + 1) (childLo lo keys i) (childHi hi keys i)
              (children.set lastIdx (finishBulkNode cfg (h'' + 1) children[lastIdx]))[i] := by
          intro i hi_c
          rw [List.length_set] at hi_c
          by_cases heq : i = lastIdx
          · subst i
            rw [List.getElem_set_self]
            exact hrec.1
          · rw [List.getElem_set_ne (Ne.symm heq)]
            have hdec : (true && decide (i = keys.length)) = false := by simp; omega
            have hi_b := hch i hi_c
            rw [hdec] at hi_b
            exact hi_b.toWF_of_nonRight
        refine ⟨WFNode.branch (by simp; omega) hmin hmax hsort hch', ?_⟩
        have hdrop_nil : children.drop (lastIdx + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simp only [Node.toList]
        rw [flatMap_set_at hlast_c, flatMap_split_at hlast_c, hdrop_nil, List.flatMap_nil,
            List.append_nil, List.append_nil, hrec.2]

/-- Top-level streaming `BulkBuilder` state (matching `BulkBuilder<K, V>` in `src/node/bulk.rs`). -/
structure BulkBuilder (K V : Type) where
  root : Option (Node K V)

def BulkBuilder.empty : BulkBuilder K V := ⟨none⟩

def BulkBuilder.toList (b : BulkBuilder K V) : List (K × V) :=
  match b.root with
  | none => []
  | some r => r.toList

def BulkBuilder.WF (cfg : Config) (b : BulkBuilder K V) : Prop :=
  match b.root with
  | none => True
  | some r => ∃ h, BulkWFNode cfg true true h none none r

/-- Push one entry `(k, v)` onto `BulkBuilder`. Returns `some b'` if `k ≥ lastKey`
    (O(1) amortized append on the right spine), or `none` if out of order (signaling
    fallback to `Tree.insert`, matching `BulkBuilder::try_push_sorted`). -/
def BulkBuilder.tryPushSorted (cfg : Config) (b : BulkBuilder K V) (k : K) (v : V) :
    Option (BulkBuilder K V) :=
  match b.root with
  | none => some ⟨some (.leaf [(k, v)])⟩
  | some r =>
      match r.rightmostEntry with
      | some (lastK, _) =>
          if lastK ≤ k then
            match bulkPushNode cfg r k v with
            | .same r' => some ⟨some r'⟩
            | .split l sep r' => some ⟨some (.branch [sep] [l, r'])⟩
          else
            none
      | none => none

/-- Finalize `BulkBuilder` into a fully valid `Tree`. -/
def BulkBuilder.finish (cfg : Config) (b : BulkBuilder K V) : Tree K V :=
  match b.root with
  | none => Tree.empty
  | some r => ⟨some (finishBulkNode cfg r.height r)⟩

/-- Helper: `BulkWFNode` height equals `h`, and `rightmostEntry` equals `toList.getLast?`. -/
theorem BulkWFNode.height_eq {cfg : Config} {isRoot isRm : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V}
    (hb : BulkWFNode cfg isRoot isRm h lo hi n) : n.height = h := by
  induction hb with
  | leaf _ _ _ => rfl
  | @branch _ _ h' _ _ keys children hlen _ _ _ _ ih =>
    cases children with
    | nil => simp at hlen
    | cons c cs =>
      simp only [Node.height]
      have h0 := ih 0 (by simp)
      simp at h0
      omega

theorem BulkWFNode.rightmostEntry_eq_getLast? {cfg : Config} {isRoot isRm : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V}
    (hb : BulkWFNode cfg isRoot isRm h lo hi n) : n.rightmostEntry = n.toList.getLast? := by
  induction hb with
  | leaf _ _ _ => simp [Node.rightmostEntry, Node.toList]
  | @branch _ _ _ _ _ keys children hlen _ _ _ hch ih =>
    have hne_c : children ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
    have hlast_idx : children.length - 1 < children.length := by
      cases children with | nil => exact absurd rfl hne_c | cons _ _ => simp
    have hgetLast : children.getLast? = some children[children.length - 1] := by
      rw [List.getLast?_eq_getElem?]; simp [hlast_idx]
    have hsplit : children = children.take (children.length - 1) ++ [children[children.length - 1]] := by
      have h1 := List.take_append_drop (children.length - 1) children
      have hdrop : children.drop (children.length - 1) = [children[children.length - 1]] := by
        apply List.ext_getElem
        · simp; omega
        · intro i _ hi2; simp at hi2; subst hi2; simp [List.getElem_drop]
      rw [hdrop] at h1; exact h1.symm
    have hne_last : children[children.length - 1].toList ≠ [] :=
      (hch (children.length - 1) hlast_idx).toList_nonempty
    rw [Node.rightmostEntry]
    split
    · rename_i hnone; rw [hgetLast] at hnone; simp at hnone
    · rename_i c hsome
      rw [hgetLast] at hsome; injection hsome with hc_eq; subst hc_eq
      rw [ih (children.length - 1) hlast_idx]
      have hflat : (Node.branch keys children).toList =
          (children.take (children.length - 1)).flatMap Node.toList ++
          children[children.length - 1].toList := by
        simp only [Node.toList]
        rw [← List.flatMap_singleton (f := Node.toList), ← List.flatMap_append, ← hsplit]
      rw [hflat, List.getLast?_append]
      cases hgl : children[children.length - 1].toList.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne_last
      | some _ => rfl

theorem BulkBuilder.tryPushSorted_spec {cfg : Config} {b : BulkBuilder K V} {k : K} {v : V}
    (hwf : b.WF cfg) {b' : BulkBuilder K V}
    (hsome : b.tryPushSorted cfg k v = some b') :
    b'.WF cfg ∧ b'.toList = alistInsert b.toList k v := by
  unfold BulkBuilder.tryPushSorted at hsome
  cases hroot : b.root with
  | none =>
    rw [hroot] at hsome
    injection hsome with hb_eq; subst hb_eq
    refine ⟨⟨0, BulkWFNode.leaf (by simp) (by have := cfg.hLeafCap; simp; omega)
      (boundedSorted_singleton ⟨trivial, trivial⟩)⟩,
      by simp [BulkBuilder.toList, hroot, Node.toList, alistInsert]⟩
  | some r =>
    rw [hroot] at hsome
    have hwf' : ∃ h, BulkWFNode cfg true true h none none r := by
      unfold BulkBuilder.WF at hwf; rwa [hroot] at hwf
    rcases hwf' with ⟨h, hr⟩
    have hne := hr.toList_nonempty
    have hlast := hr.rightmostEntry_eq_getLast?
    have hgl := List.getLast?_eq_some_getLast hne
    rw [hgl] at hlast
    dsimp only at hsome
    rw [hlast] at hsome
    dsimp only at hsome
    let lastP := r.toList.getLast hne
    by_cases hle : lastP.1 ≤ k
    · rw [if_pos hle] at hsome
      have hge : ∀ p ∈ r.toList, p.1 ≤ k := by
        intro p hp
        have hss := hr.toList_boundedSorted.1
        rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩
        have hlast_idx : r.toList.length - 1 < r.toList.length := by
          cases hrl : r.toList with | nil => exact absurd hrl hne | cons _ _ => simp
        have hlast_eq : r.toList[r.toList.length - 1]'hlast_idx = lastP := by
          have h1 := List.getLast?_eq_getElem? (l := r.toList)
          rw [hgl, List.getElem?_eq_getElem hlast_idx] at h1
          exact Option.some.inj h1.symm
        have hj_le := strictSorted_getElem_le hss (by simp; exact hj) (by simp; exact hlast_idx) (by omega)
        simp only [List.getElem_map, hlast_eq] at hj_le
        exact le_trans hj_le hle
      have hpush := bulkPushNode_spec (v := v) hr hge
      cases hres : bulkPushNode cfg r k v with
      | same r' =>
        rw [hres] at hsome hpush
        injection hsome with hb_eq; subst hb_eq
        exact ⟨⟨h, hpush.1⟩, by simpa [BulkBuilder.toList, hroot, InsertRes.toList] using hpush.2⟩
      | split l sep r' =>
        rw [hres] at hsome hpush
        injection hsome with hb_eq; subst hb_eq
        rcases hpush with ⟨⟨hsep, hl, hr'⟩, hlist⟩
        refine ⟨⟨h + 1, BulkWFNode.branch rfl (by simp) (by have := cfg.hBranchCap; simp; omega)
          (boundedSorted_singleton hsep) ?_⟩, ?_⟩
        · intro j hj
          match j with
          | 0 => simpa using hl
          | 1 => simpa using hr'
          | _ + 2 => simp at hj; omega
        · simpa [BulkBuilder.toList, hroot, Node.toList, InsertRes.toList] using hlist
    · rw [if_neg hle] at hsome
      simp at hsome

theorem BulkBuilder.finish_spec {cfg : Config} {b : BulkBuilder K V} (hwf : b.WF cfg) :
    (b.finish cfg).WF cfg ∧ (b.finish cfg).toList = b.toList := by
  unfold BulkBuilder.finish
  cases hroot : b.root with
  | none =>
    exact ⟨trivial, by simp [Tree.empty, Tree.toList, BulkBuilder.toList, hroot]⟩
  | some r =>
    have hwf' : ∃ h, BulkWFNode cfg true true h none none r := by
      unfold BulkBuilder.WF at hwf; rwa [hroot] at hwf
    rcases hwf' with ⟨h, hr⟩
    dsimp only
    rw [hr.height_eq]
    have hfin := finishBulkNode_spec hr (fun _ => rfl)
    exact ⟨⟨h, hfin.1⟩, by simp [Tree.toList, BulkBuilder.toList, hroot, hfin.2]⟩

/-- Full `FromIterator` algorithm matching `src/map.rs`: uses `BulkBuilder::tryPushSorted`
    while input stays ascending, and transparently falls back to `Tree.insert` on the first
    out-of-order key! -/
def fromListLoop (cfg : Config) (b : BulkBuilder K V) : List (K × V) → Tree K V
  | [] => b.finish cfg
  | (k, v) :: rest =>
      match b.tryPushSorted cfg k v with
      | some b' => fromListLoop cfg b' rest
      | none =>
          let t0 := (b.finish cfg).insert cfg k v
          rest.foldl (fun acc p => acc.insert cfg p.1 p.2) t0

def Tree.fromList (cfg : Config) (entries : List (K × V)) : Tree K V :=
  fromListLoop cfg BulkBuilder.empty entries

/-- Reference specification for `FromIterator`: sequential `alistInsert` from left to right. -/
def alistFromList (init : List (K × V)) (entries : List (K × V)) : List (K × V) :=
  entries.foldl (fun acc p => alistInsert acc p.1 p.2) init

theorem foldl_insert_spec {cfg : Config} (entries : List (K × V)) (t : Tree K V)
    (hwf : t.WF cfg) :
    (entries.foldl (fun acc p => acc.insert cfg p.1 p.2) t).WF cfg ∧
    (entries.foldl (fun acc p => acc.insert cfg p.1 p.2) t).toList =
      alistFromList t.toList entries := by
  induction entries generalizing t with
  | nil => exact ⟨hwf, rfl⟩
  | cons p ps ih =>
    simp only [List.foldl_cons, alistFromList]
    have h1 := Tree.insert_wf hwf p.1 p.2
    have h2 := Tree.insert_toList hwf p.1 p.2
    have hrec := ih (t.insert cfg p.1 p.2) h1
    rw [h2] at hrec
    exact hrec

theorem fromListLoop_spec {cfg : Config} (entries : List (K × V)) (b : BulkBuilder K V)
    (hwf : b.WF cfg) :
    (fromListLoop cfg b entries).WF cfg ∧
    (fromListLoop cfg b entries).toList = alistFromList b.toList entries := by
  induction entries generalizing b with
  | nil =>
    exact BulkBuilder.finish_spec hwf
  | cons p ps ih =>
    unfold fromListLoop
    cases hpush : b.tryPushSorted cfg p.1 p.2 with
    | some b' =>
      have ⟨hb'_wf, hb'_list⟩ := BulkBuilder.tryPushSorted_spec hwf hpush
      have hrec := ih b' hb'_wf
      rw [hb'_list] at hrec
      exact hrec
    | none =>
      have ⟨ht_wf, ht_list⟩ := BulkBuilder.finish_spec hwf
      have ht0_wf := Tree.insert_wf ht_wf p.1 p.2
      have ht0_list := Tree.insert_toList ht_wf p.1 p.2
      have hfold := foldl_insert_spec ps ((b.finish cfg).insert cfg p.1 p.2) ht0_wf
      rw [ht0_list, ht_list] at hfold
      exact hfold

/-- Main `FromIterator` / `BulkBuilder` theorem: for ANY input list (sorted, duplicate,
    or arbitrary order), `Tree.fromList` produces a fully valid `Tree` whose `toList`
    matches sequential `alistInsert`! -/
theorem Tree.fromList_spec {cfg : Config} (entries : List (K × V)) :
    (Tree.fromList cfg entries).WF cfg ∧
    (Tree.fromList cfg entries).toList = alistFromList [] entries :=
  fromListLoop_spec entries BulkBuilder.empty trivial

end Bulk

end BPlusTree
