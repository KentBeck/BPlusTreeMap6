import BPlusTree.Insert

/-!
# Deletion and Upward Rebalancing (Borrow, Rotate, Merge, Root Collapse) Verification

Models `src/remove.rs`, `UnderflowLeaf`, `BranchUnderflow`, `LeafNode::borrow_from_*`,
`LeafNode::merge_from_right`, `BranchNode::rotate_from_*`, `BranchNode::merge_from_right`,
and root collapse:
- `leafRemoveAt`: exact `searchLeafIdx`-based slot deletion, proved equal to `alistRemove`.
- Local sibling operations:
  - Leaf: `leafBorrowRight`, `leafBorrowLeft`, `leafMerge`.
  - Branch: `branchRotateRight`, `branchRotateLeft`, `branchMerge`.
- Parent structural updaters: `branchUpdatePair` (in-place borrow/rotate) and
  `branchMergePair` (key removal + child merge).
- `Tree.remove` / `Tree.removeEntry` / `Tree.popFirst` / `Tree.popLast`:
  proved to preserve `Tree.WF`, match `alistRemove t.toList k`, and satisfy
  `get_remove_self` / `get_remove_ne`.
-/

namespace BPlusTree

section Remove

variable {K V : Type} [LinOrd K]

theorem list_dropLast_append_getLast {α : Type} {l : List α} (hne : l ≠ []) :
    l.dropLast ++ [l.getLast hne] = l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs),
        List.getLast_cons (List.cons_ne_nil b bs), List.cons_append]
      exact congrArg (List.cons a) (ih (List.cons_ne_nil b bs))

/-- A node that satisfies all B+ tree invariants except its top-level minimum occupancy
    may be below `min` (specifically `min - 1` for a non-root underflow, or `0` for a
    collapsing/emptying root). Every proper descendant satisfies full `WFNode cfg false`. -/
inductive WeakNode (cfg : Config) : Nat → Option K → Option K → Node K V → Prop where
  | leaf {lo hi : Option K} {entries : List (K × V)} :
      entries.length ≤ cfg.leafCap →
      BoundedSorted lo hi (entries.map Prod.fst) →
      WeakNode cfg 0 lo hi (.leaf entries)
  | branch {h : Nat} {lo hi : Option K} {keys : List K} {children : List (Node K V)} :
      keys.length + 1 = children.length →
      keys.length ≤ cfg.branchCap →
      BoundedSorted lo hi keys →
      (∀ i (hi_c : i < children.length),
        WFNode cfg false h (childLo lo keys i) (childHi hi keys i) children[i]) →
      WeakNode cfg (h + 1) lo hi (.branch keys children)

/-- Number of entries in a leaf, or number of separator keys in a branch. -/
def Node.nodeLen : Node K V → Nat
  | .leaf entries => entries.length
  | .branch keys _ => keys.length

/-- Minimum occupancy required for a non-root node at height `h`. -/
def Config.minAt (cfg : Config) : Nat → Nat
  | 0 => cfg.leafMin
  | _ + 1 => cfg.branchMin

theorem Config.minAt_ge_two (cfg : Config) (h : Nat) : 2 ≤ cfg.minAt h := by
  cases h with
  | zero => exact cfg.leafMin_ge_two
  | succ _ => exact cfg.branchMin_ge_two

theorem WFNode.toWeak {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V} (hwf : WFNode cfg isRoot h lo hi n) :
    WeakNode cfg h lo hi n := by
  cases hwf with
  | leaf _ hmax hsort => exact WeakNode.leaf hmax hsort
  | branch hlen _ hmax hsort hch => exact WeakNode.branch hlen hmax hsort hch

theorem WFNode.nodeLen_ge_min {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V} (hwf : WFNode cfg isRoot h lo hi n) :
    (if isRoot then 1 else cfg.minAt h) ≤ n.nodeLen := by
  cases hwf with
  | leaf hmin _ _ => exact hmin
  | branch _ hmin _ _ _ => exact hmin

theorem WeakNode.toWF {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V}
    (hw : WeakNode cfg h lo hi n)
    (hmin : (if isRoot then 1 else cfg.minAt h) ≤ n.nodeLen) :
    WFNode cfg isRoot h lo hi n := by
  cases hw with
  | leaf hmax hsort => exact WFNode.leaf hmin hmax hsort
  | branch hlen hmax hsort hch => exact WFNode.branch hlen hmin hmax hsort hch

/-! ## Leaf Slot Removal (`searchLeafIdx` equivalence to `alistRemove`) -/

/-- Models `search_leaf_keys` followed by `LeafNode::remove_at`. -/
def leafRemoveAt (entries : List (K × V)) (k : K) : List (K × V) :=
  let idx := searchLeafIdx entries k
  match entries[idx]? with
  | some (k', _) =>
      if k = k' then entries.take idx ++ entries.drop (idx + 1)
      else entries
  | none => entries

theorem leafRemoveAt_eq_alistRemove {entries : List (K × V)} {k : K}
    (hsort : StrictSorted (entries.map Prod.fst)) :
    leafRemoveAt entries k = alistRemove entries k := by
  induction entries with
  | nil => rfl
  | cons p ps ih =>
    unfold leafRemoveAt
    simp only [searchLeafIdx]
    by_cases hlt : p.1 < k
    · rw [if_pos hlt]
      have hne : k ≠ p.1 := ne_of_gt hlt
      simp only [alistRemove, hne, ↓reduceIte]
      have hidx : (p :: ps)[1 + searchLeafIdx ps k]? = ps[searchLeafIdx ps k]? := by
        rw [Nat.add_comm]; rfl
      rw [hidx]
      have hrec := ih hsort.2
      unfold leafRemoveAt at hrec
      dsimp only at hrec
      cases hget : ps[searchLeafIdx ps k]? with
      | none =>
        rw [hget] at hrec
        dsimp only at hrec ⊢
        rw [← hrec]
      | some q =>
        rw [hget] at hrec
        dsimp only at hrec ⊢
        by_cases heq : k = q.1
        · rw [if_pos heq] at hrec
          rw [if_pos heq]
          have htd : (p :: ps).take (1 + searchLeafIdx ps k) ++
              (p :: ps).drop (1 + searchLeafIdx ps k + 1) =
              p :: (ps.take (searchLeafIdx ps k) ++ ps.drop (searchLeafIdx ps k + 1)) := by
            have h1 : 1 + searchLeafIdx ps k = searchLeafIdx ps k + 1 := by omega
            rw [h1]; rfl
          rw [htd, hrec]
        · rw [if_neg heq] at hrec
          rw [if_neg heq, ← hrec]
    · rw [if_neg hlt]
      simp only [List.getElem?_cons_zero, alistRemove]
      by_cases heq : k = p.1
      · rw [if_pos heq, if_pos heq]
        rfl
      · rw [if_neg heq, if_neg heq]
        have hlt_p : k < p.1 := lt_of_le_of_ne (le_of_not_lt hlt) heq
        symm
        congr 1
        apply alistRemove_none_of_not_mem
        intro q hq
        exact ne_of_gt (LinOrd.lt_trans hlt_p (hsort.1 q.1 (List.mem_map_of_mem hq)))

theorem alistRemove_length (entries : List (K × V)) (k : K) :
    entries.length - 1 ≤ (alistRemove entries k).length ∧
    (alistRemove entries k).length ≤ entries.length := by
  induction entries with
  | nil => simp [alistRemove]
  | cons p ps ih =>
    simp only [alistRemove]
    split <;> simp <;> omega

/-! ## Local Adjacent-Sibling Operations (Leaf Borrow/Merge & Branch Rotate/Merge) -/

/-- Outcome of rebalancing two adjacent siblings `(left, sep, right)`:
    either two updated siblings with a new separator (borrow/rotate),
    or a single merged sibling. -/
inductive PairRes (K V : Type) where
  | two (left : Node K V) (sep : K) (right : Node K V)
  | one (merged : Node K V)

def PairRes.toList : PairRes K V → List (K × V)
  | .two l _ r => l.toList ++ r.toList
  | .one m => m.toList

def PairRes.WF (cfg : Config) (h : Nat) (lo hi : Option K) : PairRes K V → Prop
  | .two l sep r =>
      InBounds lo hi sep ∧
      WFNode cfg false h lo (some sep) l ∧
      WFNode cfg false h (some sep) hi r
  | .one m =>
      WFNode cfg false h lo hi m

/-- Helper: `BoundedSorted` of `left ++ right` across a separator `sep` when `lo ≤ sep < hi`. -/
theorem leaf_merge_sorted {lo hi : Option K} {sep : K} {l r : List (K × V)}
    (hl : BoundedSorted lo (some sep) (l.map Prod.fst))
    (hr : BoundedSorted (some sep) hi (r.map Prod.fst))
    (hsep : InBounds lo hi sep) :
    BoundedSorted lo hi ((l ++ r).map Prod.fst) := by
  rw [List.map_append]
  exact boundedSorted_append hl hr hsep.1 hsep.2

/-- Borrow the first entry from `right` leaf into the back of `left` leaf. -/
def leafBorrowRight (l r : List (K × V)) : PairRes K V :=
  match r with
  | p :: q :: rest => .two (.leaf (l ++ [p])) q.1 (.leaf (q :: rest))
  | _ => .one (.leaf (l ++ r))

theorem leafBorrowRight_spec {cfg : Config} {lo hi : Option K} {sep : K}
    {l r : List (K × V)}
    (hl_min : cfg.leafMin - 1 ≤ l.length) (hl_max : l.length < cfg.leafCap)
    (hr_min : cfg.leafMin < r.length) (hr_max : r.length ≤ cfg.leafCap)
    (hsep : InBounds lo hi sep)
    (hl_sort : BoundedSorted lo (some sep) (l.map Prod.fst))
    (hr_sort : BoundedSorted (some sep) hi (r.map Prod.fst)) :
    (leafBorrowRight l r).WF cfg 0 lo hi ∧
    (leafBorrowRight l r).toList = l ++ r := by
  have hge2 := cfg.leafMin_ge_two
  cases r with
  | nil => simp at hr_min
  | cons p rest =>
    cases rest with
    | nil => simp at hr_min; omega
    | cons q qs =>
      simp only [leafBorrowRight]
      have hmerge := leaf_merge_sorted hl_sort hr_sort hsep
      have hidx_lt : l.length + 1 < ((l ++ p :: q :: qs).map Prod.fst).length := by simp
      have hget_q : ((l ++ p :: q :: qs).map Prod.fst)[l.length + 1]'hidx_lt = q.1 := by
        rw [List.getElem_map, List.getElem_append_right (by omega)]
        have hsub : l.length + 1 - l.length = 1 := by omega
        simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
      have htake_eq : (l ++ p :: q :: qs).take (l.length + 1) = l ++ [p] := by
        rw [List.take_append]; rfl
      have hdrop_eq : (l ++ p :: q :: qs).drop (l.length + 1) = q :: qs := by
        rw [List.drop_append]; rfl
      have hq_in : InBounds lo hi q.1 := by
        rw [← hget_q]; exact hmerge.2 _ (List.getElem_mem hidx_lt)
      have hl'_sort : BoundedSorted lo (some q.1) ((l ++ [p]).map Prod.fst) := by
        rw [← htake_eq, List.map_take, ← hget_q]
        exact boundedSorted_take_lt hmerge hidx_lt
      have hr'_sort : BoundedSorted (some q.1) hi ((q :: qs).map Prod.fst) := by
        rw [← hdrop_eq, List.map_drop, ← hget_q]
        exact boundedSorted_drop_ge hmerge hidx_lt
      refine ⟨⟨hq_in,
        WFNode.leaf (by simp; omega) (by simp; omega) hl'_sort,
        WFNode.leaf (by simp at hr_min ⊢; omega) (by simp at hr_max ⊢; omega) hr'_sort⟩, ?_⟩
      simp [PairRes.toList, Node.toList]

/-- Borrow the last entry from `left` leaf into the front of `right` leaf. -/
def leafBorrowLeft (l r : List (K × V)) : PairRes K V :=
  match l.getLast? with
  | some p => .two (.leaf l.dropLast) p.1 (.leaf (p :: r))
  | none => .one (.leaf r)

theorem leafBorrowLeft_spec {cfg : Config} {lo hi : Option K} {sep : K}
    {l r : List (K × V)}
    (hl_min : cfg.leafMin < l.length) (hl_max : l.length ≤ cfg.leafCap)
    (hr_min : cfg.leafMin - 1 ≤ r.length) (hr_max : r.length < cfg.leafCap)
    (hsep : InBounds lo hi sep)
    (hl_sort : BoundedSorted lo (some sep) (l.map Prod.fst))
    (hr_sort : BoundedSorted (some sep) hi (r.map Prod.fst)) :
    (leafBorrowLeft l r).WF cfg 0 lo hi ∧
    (leafBorrowLeft l r).toList = l ++ r := by
  have hge2 := cfg.leafMin_ge_two
  have hl_ne : l ≠ [] := by intro h0; rw [h0] at hl_min; simp at hl_min
  have hlast_idx : l.length - 1 < l.length := by omega
  have hgetLast : l.getLast? = some l[l.length - 1] := by
    rw [List.getLast?_eq_getElem?]; simp [hlast_idx]
  unfold leafBorrowLeft
  rw [hgetLast]
  let p := l[l.length - 1]
  have hl_split : l.dropLast ++ [p] = l := by
    have h1 := list_dropLast_append_getLast hl_ne
    have h2 : l.getLast hl_ne = p := by
      have h3 := List.getLast?_eq_some_getLast hl_ne
      rw [hgetLast] at h3
      exact (Option.some.inj h3).symm
    rwa [h2] at h1
  have hmerge := leaf_merge_sorted hl_sort hr_sort hsep
  have hidx_lt : l.length - 1 < ((l ++ r).map Prod.fst).length := by simp; omega
  have hget_p : ((l ++ r).map Prod.fst)[l.length - 1]'hidx_lt = p.1 := by
    rw [List.getElem_map, List.getElem_append_left hlast_idx]
  have htake_eq : (l ++ r).take (l.length - 1) = l.dropLast := by
    rw [List.take_append_of_le_length (by omega), List.dropLast_eq_take]
  have hdrop_eq : (l ++ r).drop (l.length - 1) = p :: r := by
    rw [← hl_split, List.append_assoc, List.singleton_append]
    rw [show (l.dropLast ++ [p]).length - 1 = l.dropLast.length + 0 by simp, List.drop_append]
    rfl
  have hp_in : InBounds lo hi p.1 := by
    rw [← hget_p]; exact hmerge.2 _ (List.getElem_mem hidx_lt)
  have hl'_sort : BoundedSorted lo (some p.1) (l.dropLast.map Prod.fst) := by
    rw [← htake_eq, List.map_take, ← hget_p]
    exact boundedSorted_take_lt hmerge hidx_lt
  have hr'_sort : BoundedSorted (some p.1) hi ((p :: r).map Prod.fst) := by
    rw [← hdrop_eq, List.map_drop, ← hget_p]
    exact boundedSorted_drop_ge hmerge hidx_lt
  refine ⟨⟨hp_in,
    WFNode.leaf (by simp; omega) (by simp; omega) hl'_sort,
    WFNode.leaf (by simp; omega) (by simp; omega) hr'_sort⟩, ?_⟩
  simp only [PairRes.toList, Node.toList]
  rw [← List.singleton_append, ← List.append_assoc, hl_split]

/-- Rotate one key/child from `right` branch through `sep` into the back of `left` branch. -/
def branchRotateRight (lks : List K) (lcs : List (Node K V)) (sep : K)
    (rks : List K) (rcs : List (Node K V)) : PairRes K V :=
  match rks, rcs with
  | rk :: rks', rc :: rcs' =>
      .two (.branch (lks ++ [sep]) (lcs ++ [rc])) rk (.branch rks' rcs')
  | _, _ => .one (.branch (lks ++ sep :: rks) (lcs ++ rcs))

/-- Rotate one key/child from `left` branch through `sep` into the front of `right` branch. -/
def branchRotateLeft (lks : List K) (lcs : List (Node K V)) (sep : K)
    (rks : List K) (rcs : List (Node K V)) : PairRes K V :=
  match lks.getLast?, lcs.getLast? with
  | some lk, some lc =>
      .two (.branch lks.dropLast lcs.dropLast) lk (.branch (sep :: rks) (lc :: rcs))
  | _, _ => .one (.branch (lks ++ sep :: rks) (lcs ++ rcs))

/-- Helper: combined keys `lks ++ sep :: rks` and children `lcs ++ rcs` of two valid
    adjacent branches are fence-valid! Used by `branchMerge`, `branchRotateRight`,
    `branchRotateLeft`, AND `Bulk.rebalanceBranchPair`! -/
theorem branch_combine_pair_wf {cfg : Config} {h : Nat} {lo hi : Option K} {sep : K}
    {lks rks : List K} {lcs rcs : List (Node K V)}
    (hl_len : lks.length + 1 = lcs.length)
    (hr_len : rks.length + 1 = rcs.length)
    (hsep : InBounds lo hi sep)
    (hl_sort : BoundedSorted lo (some sep) lks)
    (hr_sort : BoundedSorted (some sep) hi rks)
    (hl_ch : ∀ i (hi_c : i < lcs.length),
      WFNode cfg false h (childLo lo lks i) (childHi (some sep) lks i) lcs[i])
    (hr_ch : ∀ i (hi_c : i < rcs.length),
      WFNode cfg false h (childLo (some sep) rks i) (childHi hi rks i) rcs[i]) :
    let keys := lks ++ sep :: rks
    let children := lcs ++ rcs
    keys.length + 1 = children.length ∧
    BoundedSorted lo hi keys ∧
    (∀ j (hj : j < children.length),
      WFNode cfg false h (childLo lo keys j) (childHi hi keys j) children[j]) := by
  dsimp only
  -- First show every key in `rks` is strictly `> sep` because `rcs[0]` is a non-empty child in `[some sep, some rks[0])`.
  have hr_gt : ∀ y ∈ rks, sep < y := by
    intro y hy
    rcases List.getElem_of_mem hy with ⟨i, hi_k, rfl⟩
    have h0k : 0 < rks.length := by omega
    have h0c : 0 < rcs.length := by omega
    have h0_wf : WFNode cfg false h (some sep) (some (rks[0]'h0k)) (rcs[0]'h0c) := by
      have h0 := hr_ch 0 h0c
      simpa [childLo_zero, childHi_lt hi h0k] using h0
    have hsep_lt_0 : sep < rks[0]'h0k := strictLo_of_wfNode_hi h0_wf sep rfl
    have hle : rks[0]'h0k ≤ rks[i] := strictSorted_getElem_le hr_sort.1 h0k hi_k (by omega)
    exact lt_of_lt_of_le hsep_lt_0 hle
  refine ⟨by simp; omega, boundedSorted_append_sep hl_sort hsep hr_sort hr_gt, ?_⟩
  intro j hj
  by_cases hj_l : j < lcs.length
  · rw [List.getElem_append_left hj_l]
    have hlo_eq : childLo lo (lks ++ sep :: rks) j = childLo lo lks j := by
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [childLo_succ]
        rw [List.getElem?_append_left (by omega)]
    have hhi_eq : childHi hi (lks ++ sep :: rks) j = childHi (some sep) lks j := by
      unfold childHi
      by_cases hjk : j < lks.length
      · rw [List.getElem?_append_left hjk]
        simp [hjk]
      · have hjeq : j = lks.length := by omega
        subst hjeq
        rw [List.getElem?_append_right (Nat.le_refl _)]
        have hsub : lks.length - lks.length = 0 := by omega
        rw [hsub]
        have hnone : lks[lks.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
        rw [hnone]
        rfl
    rw [hlo_eq, hhi_eq]
    exact hl_ch j hj_l
  · rw [List.getElem_append_right (by omega)]
    let idx := j - lcs.length
    have hidx_r : idx < rcs.length := by simp at hj; omega
    have hlo_eq : childLo lo (lks ++ sep :: rks) j = childLo (some sep) rks idx := by
      have hj_pos : j ≠ 0 := by omega
      unfold childLo
      rw [if_neg hj_pos]
      by_cases hidx0 : idx = 0
      · rw [if_pos hidx0]
        rw [List.getElem?_append_right (by omega)]
        have hsub : j - 1 - lks.length = 0 := by omega
        rw [hsub]; rfl
      · rw [if_neg hidx0]
        rw [List.getElem?_append_right (by omega)]
        have hsub : j - 1 - lks.length = (idx - 1) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]
    have hhi_eq : childHi hi (lks ++ sep :: rks) j = childHi hi rks idx := by
      unfold childHi
      rw [List.getElem?_append_right (by omega)]
      have hsub : j - lks.length = idx + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]
    rw [hlo_eq, hhi_eq]
    exact hr_ch idx hidx_r

/-- General split of a fence-valid `(keys, children)` at arbitrary index `m < keys.length`!
    Unifies `branchRotateRight`, `branchRotateLeft`, AND `Bulk.rebalanceBranchPair`! -/
theorem branch_split_at_wf {cfg : Config} {h : Nat} {lo hi : Option K}
    {keys : List K} {children : List (Node K V)} {m : Nat}
    (hlen : keys.length + 1 = children.length)
    (hsort : BoundedSorted lo hi keys)
    (hch : ∀ j (hj : j < children.length),
      WFNode cfg false h (childLo lo keys j) (childHi hi keys j) children[j])
    (hm : m < keys.length)
    (hl_min : cfg.branchMin ≤ m) (hl_max : m ≤ cfg.branchCap)
    (hr_min : cfg.branchMin ≤ keys.length - (m + 1))
    (hr_max : keys.length - (m + 1) ≤ cfg.branchCap) :
    InBounds lo hi keys[m] ∧
    WFNode cfg false (h + 1) lo (some keys[m])
      (.branch (keys.take m) (children.take (m + 1))) ∧
    WFNode cfg false (h + 1) (some keys[m]) hi
      (.branch (keys.drop (m + 1)) (children.drop (m + 1))) := by
  let sep := keys[m]
  have hsep_in : InBounds lo hi sep := hsort.2 sep (List.getElem_mem hm)
  have hget_m : keys[m]? = some sep := List.getElem?_eq_getElem hm
  refine ⟨hsep_in, ?_, ?_⟩
  · refine WFNode.branch (by simp; omega) (by simp; omega) (by simp; omega)
      (boundedSorted_take_lt hsort hm) ?_
    intro j hj
    have hj_lt : j < m + 1 := by simp at hj; omega
    have hj_c : j < children.length := by omega
    rw [List.getElem_take]
    have hlo_eq : childLo lo (keys.take m) j = childLo lo keys j := by
      cases j with
      | zero => rfl
      | succ j' => simp only [childLo_succ]; rw [List.getElem?_take_of_lt (by omega)]
    have hhi_eq : childHi (some sep) (keys.take m) j = childHi hi keys j := by
      unfold childHi
      by_cases hjm : j < m
      · rw [List.getElem?_take_of_lt hjm]; simp [show j < keys.length by omega]
      · have hjeq : j = m := by omega
        subst j
        have hnone : (keys.take m)[m]? = none := List.getElem?_eq_none (by simp; omega)
        rw [hnone, hget_m]
    rw [hlo_eq, hhi_eq]
    exact hch j hj_c
  · refine WFNode.branch (by simp; omega) (by simp; omega) (by simp; omega)
      (boundedSorted_drop_succ_gt hsort hm).1 ?_
    intro j hj
    have hj_c : m + 1 + j < children.length := by simp at hj; omega
    rw [List.getElem_drop]
    have hlo_eq : childLo (some sep) (keys.drop (m + 1)) j = childLo lo keys (m + 1 + j) := by
      cases j with
      | zero => simp only [childLo_zero, Nat.add_zero, childLo_succ_lt lo hm]; rfl
      | succ j' =>
        have h1 : m + 1 + (j' + 1) = (m + 1 + j') + 1 := by omega
        rw [h1, childLo_succ, childLo_succ, List.getElem?_drop]
    have hhi_eq : childHi hi (keys.drop (m + 1)) j = childHi hi keys (m + 1 + j) := by
      unfold childHi; rw [List.getElem?_drop]
    rw [hlo_eq, hhi_eq]
    exact hch (m + 1 + j) hj_c

theorem branchRotateRight_spec {cfg : Config} {h : Nat} {lo hi : Option K} {sep : K}
    {lks rks : List K} {lcs rcs : List (Node K V)}
    (hl_len : lks.length + 1 = lcs.length) (hr_len : rks.length + 1 = rcs.length)
    (hl_min : cfg.branchMin - 1 ≤ lks.length) (hl_max : lks.length < cfg.branchCap)
    (hr_min : cfg.branchMin < rks.length) (hr_max : rks.length ≤ cfg.branchCap)
    (hsep : InBounds lo hi sep)
    (hl_sort : BoundedSorted lo (some sep) lks)
    (hr_sort : BoundedSorted (some sep) hi rks)
    (hl_ch : ∀ i (hi_c : i < lcs.length),
      WFNode cfg false h (childLo lo lks i) (childHi (some sep) lks i) lcs[i])
    (hr_ch : ∀ i (hi_c : i < rcs.length),
      WFNode cfg false h (childLo (some sep) rks i) (childHi hi rks i) rcs[i]) :
    (branchRotateRight lks lcs sep rks rcs).WF cfg (h + 1) lo hi ∧
    (branchRotateRight lks lcs sep rks rcs).toList =
      lcs.flatMap Node.toList ++ rcs.flatMap Node.toList := by
  have hge2 := cfg.branchMin_ge_two
  cases rks with
  | nil => simp at hr_min
  | cons rk rks' =>
    cases rcs with
    | nil => simp at hr_len
    | cons rc rcs' =>
      simp only [branchRotateRight]
      have ⟨hclen, hcsort, hcch⟩ :=
        branch_combine_pair_wf hl_len hr_len hsep hl_sort hr_sort hl_ch hr_ch
      let allK := lks ++ sep :: rk :: rks'
      let allC := lcs ++ rc :: rcs'
      let m := lks.length + 1
      have hm_lt : m < allK.length := by simp [allK, m]
      have hget_m : allK[m]'hm_lt = rk := by
        simp only [allK, m]
        rw [List.getElem_append_right (by omega)]
        have hsub : lks.length + 1 - lks.length = 1 := by omega
        simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
      have htk_k : allK.take m = lks ++ [sep] := by
        simp only [allK, m]; rw [List.take_append]; rfl
      have hdr_k : allK.drop (m + 1) = rks' := by
        simp only [allK, m]
        rw [show lks.length + 1 + 1 = lks.length + 2 by omega, List.drop_append]; rfl
      have htk_c : allC.take (m + 1) = lcs ++ [rc] := by
        simp only [allC, m]
        rw [show lks.length + 1 + 1 = lcs.length + 1 by omega, List.take_append]; rfl
      have hdr_c : allC.drop (m + 1) = rcs' := by
        simp only [allC, m]
        rw [show lks.length + 1 + 1 = lcs.length + 1 by omega, List.drop_append]; rfl
      have hsp := branch_split_at_wf (cfg := cfg) (m := m) hclen hcsort hcch hm_lt
        (by omega) (by omega)
        (by simp [allK, m] at hr_min ⊢; omega)
        (by simp [allK, m] at hr_max ⊢; omega)
      rw [hget_m, htk_k, hdr_k, htk_c, hdr_c] at hsp
      refine ⟨hsp, ?_⟩
      simp [PairRes.toList, Node.toList, List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem branchRotateLeft_spec {cfg : Config} {h : Nat} {lo hi : Option K} {sep : K}
    {lks rks : List K} {lcs rcs : List (Node K V)}
    (hl_len : lks.length + 1 = lcs.length) (hr_len : rks.length + 1 = rcs.length)
    (hl_min : cfg.branchMin < lks.length) (hl_max : lks.length ≤ cfg.branchCap)
    (hr_min : cfg.branchMin - 1 ≤ rks.length) (hr_max : rks.length < cfg.branchCap)
    (hsep : InBounds lo hi sep)
    (hl_sort : BoundedSorted lo (some sep) lks)
    (hr_sort : BoundedSorted (some sep) hi rks)
    (hl_ch : ∀ i (hi_c : i < lcs.length),
      WFNode cfg false h (childLo lo lks i) (childHi (some sep) lks i) lcs[i])
    (hr_ch : ∀ i (hi_c : i < rcs.length),
      WFNode cfg false h (childLo (some sep) rks i) (childHi hi rks i) rcs[i]) :
    (branchRotateLeft lks lcs sep rks rcs).WF cfg (h + 1) lo hi ∧
    (branchRotateLeft lks lcs sep rks rcs).toList =
      lcs.flatMap Node.toList ++ rcs.flatMap Node.toList := by
  have hge2 := cfg.branchMin_ge_two
  have hlks_ne : lks ≠ [] := by intro h0; rw [h0] at hl_min; simp at hl_min
  have hlcs_ne : lcs ≠ [] := by intro h0; rw [h0] at hl_len; simp at hl_len
  have hlk_idx : lks.length - 1 < lks.length := by omega
  have hlc_idx : lcs.length - 1 < lcs.length := by omega
  have hgetLastK : lks.getLast? = some lks[lks.length - 1] := by
    rw [List.getLast?_eq_getElem?]; simp [hlk_idx]
  have hgetLastC : lcs.getLast? = some lcs[lcs.length - 1] := by
    rw [List.getLast?_eq_getElem?]; simp [hlc_idx]
  unfold branchRotateLeft
  rw [hgetLastK, hgetLastC]
  let lk := lks[lks.length - 1]
  let lc := lcs[lcs.length - 1]
  have hlks_split : lks.dropLast ++ [lk] = lks := by
    have h1 := list_dropLast_append_getLast hlks_ne
    have h2 : lks.getLast hlks_ne = lk := by
      have h3 := List.getLast?_eq_some_getLast hlks_ne
      rw [hgetLastK] at h3; exact (Option.some.inj h3).symm
    rwa [h2] at h1
  have hlcs_split : lcs.dropLast ++ [lc] = lcs := by
    have h1 := list_dropLast_append_getLast hlcs_ne
    have h2 : lcs.getLast hlcs_ne = lc := by
      have h3 := List.getLast?_eq_some_getLast hlcs_ne
      rw [hgetLastC] at h3; exact (Option.some.inj h3).symm
    rwa [h2] at h1
  have ⟨hclen, hcsort, hcch⟩ :=
    branch_combine_pair_wf hl_len hr_len hsep hl_sort hr_sort hl_ch hr_ch
  let allK := lks ++ sep :: rks
  let allC := lcs ++ rcs
  let m := lks.length - 1
  have hm_lt : m < allK.length := by simp [allK, m]; omega
  have hget_m : allK[m]'hm_lt = lk := by
    simp only [allK, m]; rw [List.getElem_append_left hlk_idx]
  have htk_k : allK.take m = lks.dropLast := by
    simp only [allK, m]; rw [List.take_append_of_le_length (by omega), List.dropLast_eq_take]
  have hdr_k : allK.drop (m + 1) = sep :: rks := by
    simp only [allK, m]
    rw [show lks.length - 1 + 1 = lks.length + 0 by omega, List.drop_append]; rfl
  have htk_c : allC.take (m + 1) = lcs.dropLast := by
    simp only [allC, m]; rw [List.take_append_of_le_length (by omega), List.dropLast_eq_take]
    congr 1; omega
  have hdr_c : allC.drop (m + 1) = lc :: rcs := by
    simp only [allC, m]
    rw [← hlcs_split, List.append_assoc, List.singleton_append]
    have hdl : lcs.dropLast.length = lcs.length - 1 := List.length_dropLast
    rw [show lks.length - 1 + 1 = lcs.dropLast.length + 0 by omega, List.drop_append]; rfl
  have hsp := branch_split_at_wf (cfg := cfg) (m := m) hclen hcsort hcch hm_lt
    (by omega) (by omega)
    (by simp [allK, m]; omega)
    (by simp [allK, m]; omega)
  rw [hget_m, htk_k, hdr_k, htk_c, hdr_c] at hsp
  refine ⟨hsp, ?_⟩
  simp only [PairRes.toList, Node.toList]
  have hsing : [lc].flatMap Node.toList = lc.toList := List.flatMap_singleton _ _
  rw [List.flatMap_cons, ← List.append_assoc, ← hsing, ← List.flatMap_append, hlcs_split]

/-- Unified pair rebalancer for two same-height adjacent siblings where one may have
    `nodeLen = minAt h - 1` and the other has `minAt h ≤ nodeLen ≤ cap`. -/
def rebalancePair (cfg : Config) (left : Node K V) (sep : K) (right : Node K V) : PairRes K V :=
  match left, right with
  | .leaf l, .leaf r =>
      if l.length < cfg.leafMin ∧ r.length > cfg.leafMin then
        leafBorrowRight l r
      else if r.length < cfg.leafMin ∧ l.length > cfg.leafMin then
        leafBorrowLeft l r
      else
        .one (.leaf (l ++ r))
  | .branch lks lcs, .branch rks rcs =>
      if lks.length < cfg.branchMin ∧ rks.length > cfg.branchMin then
        branchRotateRight lks lcs sep rks rcs
      else if rks.length < cfg.branchMin ∧ lks.length > cfg.branchMin then
        branchRotateLeft lks lcs sep rks rcs
      else
        .one (.branch (lks ++ sep :: rks) (lcs ++ rcs))
  | _, _ => .one left

theorem rebalancePair_spec {cfg : Config} {h : Nat} {lo hi : Option K} {sep : K}
    {left right : Node K V}
    (hl : WeakNode cfg h lo (some sep) left)
    (hr : WeakNode cfg h (some sep) hi right)
    (hsep : InBounds lo hi sep)
    (hmin_case :
      (left.nodeLen = cfg.minAt h - 1 ∧ cfg.minAt h ≤ right.nodeLen) ∨
      (cfg.minAt h ≤ left.nodeLen ∧ right.nodeLen = cfg.minAt h - 1)) :
    (rebalancePair cfg left sep right).WF cfg h lo hi ∧
    (rebalancePair cfg left sep right).toList = left.toList ++ right.toList := by
  cases hl with
  | @leaf _ _ l hl_max hl_sort =>
    cases hr with
    | @leaf _ _ r hr_max hr_sort =>
      have htwo := cfg.two_mul_leafMin
      have hge2 := cfg.leafMin_ge_two
      simp only [Node.nodeLen, Config.minAt] at hmin_case
      unfold rebalancePair
      dsimp only
      by_cases h1 : l.length < cfg.leafMin ∧ r.length > cfg.leafMin
      · rw [if_pos h1]
        simpa [Node.toList] using leafBorrowRight_spec (by omega) (by omega) h1.2 hr_max hsep hl_sort hr_sort
      · rw [if_neg h1]
        by_cases h2 : r.length < cfg.leafMin ∧ l.length > cfg.leafMin
        · rw [if_pos h2]
          simpa [Node.toList] using leafBorrowLeft_spec h2.2 hl_max (by omega) (by omega) hsep hl_sort hr_sort
        · rw [if_neg h2]
          have hsum : l.length + r.length = 2 * cfg.leafMin - 1 := by omega
          refine ⟨WFNode.leaf (by simp; omega) (by simp; omega)
            (leaf_merge_sorted hl_sort hr_sort hsep), by simp [PairRes.toList, Node.toList]⟩
  | @branch h' _ _ lks lcs hl_len hl_max hl_sort hl_ch =>
    cases hr with
    | @branch _ _ _ rks rcs hr_len hr_max hr_sort hr_ch =>
      have htwo := cfg.two_mul_branchMin
      have hge2 := cfg.branchMin_ge_two
      simp only [Node.nodeLen, Config.minAt] at hmin_case
      unfold rebalancePair
      dsimp only
      by_cases h1 : lks.length < cfg.branchMin ∧ rks.length > cfg.branchMin
      · rw [if_pos h1]
        simpa [Node.toList] using branchRotateRight_spec hl_len hr_len
          (by omega) (by omega) h1.2 hr_max hsep hl_sort hr_sort hl_ch hr_ch
      · rw [if_neg h1]
        by_cases h2 : rks.length < cfg.branchMin ∧ lks.length > cfg.branchMin
        · rw [if_pos h2]
          simpa [Node.toList] using branchRotateLeft_spec hl_len hr_len
            h2.2 hl_max (by omega) (by omega) hsep hl_sort hr_sort hl_ch hr_ch
        · rw [if_neg h2]
          have hsum : lks.length + 1 + rks.length = 2 * cfg.branchMin := by omega
          have ⟨hclen, hcsort, hcch⟩ :=
            branch_combine_pair_wf hl_len hr_len hsep hl_sort hr_sort hl_ch hr_ch
          refine ⟨WFNode.branch hclen (by simp; omega) (by simp; omega) hcsort hcch,
            by simp [PairRes.toList, Node.toList, List.flatMap_append]⟩

/-! ## Parent Branch Structural Updaters (`branchUpdatePair` & `branchMergePair`) -/

/-- Replace separator `keys[p]` and adjacent children `(children[p], children[p + 1])`. -/
def branchUpdatePair (keys : List K) (children : List (Node K V))
    (p : Nat) (newL : Node K V) (newSep : K) (newR : Node K V) : Node K V :=
  .branch (keys.set p newSep) ((children.set p newL).set (p + 1) newR)

theorem boundedSorted_set_at {lo hi : Option K} {keys : List K} {p : Nat} {newSep : K}
    (hsort : BoundedSorted lo hi keys) (hp : p < keys.length)
    (hsep : InBounds (childLo lo keys p) (childHi hi keys (p + 1)) newSep)
    (hstrict_lo : ∀ l, childLo lo keys p = some l → l < newSep) :
    BoundedSorted lo hi (keys.set p newSep) := by
  have hsep_in : InBounds lo hi newSep := by
    constructor
    · cases p with
      | zero => exact hsep.1
      | succ p' =>
        have hp'_k : p' < keys.length := by omega
        have hlo_s : LoBound (childLo lo keys (p' + 1)) newSep := hsep.1
        rw [childLo_succ_lt lo hp'_k] at hlo_s
        exact loLe_of_loBound (hsort.2 keys[p'] (List.getElem_mem hp'_k)).1 newSep hlo_s
    · by_cases hlt : p + 1 < keys.length
      · have hhi_s : HiBound (childHi hi keys (p + 1)) newSep := hsep.2
        rw [childHi_lt hi hlt] at hhi_s
        exact hiLe_of_hiBound (hsort.2 keys[p + 1] (List.getElem_mem hlt)).2 newSep hhi_s
      · have heq : p + 1 = keys.length := by omega
        rw [heq, childHi_end] at hsep
        exact hsep.2
  have hsorted : StrictSorted (keys.set p newSep) := by
    apply strictSorted_of_getElem
    intro i j hi_len hj_len hij
    rw [List.length_set] at hi_len hj_len
    by_cases hip : i = p
    · subst i
      have hjne : p ≠ j := by omega
      rw [List.getElem_set_self, List.getElem_set_ne hjne]
      have hhi_s : HiBound (childHi hi keys (p + 1)) newSep := hsep.2
      rw [childHi_lt hi (by omega : p + 1 < keys.length)] at hhi_s
      have hle : keys[p + 1]'(by omega) ≤ keys[j] :=
        strictSorted_getElem_le hsort.1 (by omega) hj_len (by omega)
      exact lt_of_lt_of_le hhi_s hle
    · by_cases hjp : j = p
      · subst j
        have hine : p ≠ i := by omega
        rw [List.getElem_set_ne hine, List.getElem_set_self]
        cases p with
        | zero => omega
        | succ p' =>
          have hp'_k : p' < keys.length := by omega
          have hi_k : i < keys.length := by simp at hi_len; exact hi_len
          have hlt_sep : keys[p'] < newSep := hstrict_lo keys[p'] (childLo_succ_lt lo hp'_k)
          have hle : keys[i] ≤ keys[p'] :=
            strictSorted_getElem_le hsort.1 hi_k hp'_k (by omega : i ≤ p')
          exact lt_of_le_of_lt hle hlt_sep
      · rw [List.getElem_set_ne (Ne.symm hip), List.getElem_set_ne (Ne.symm hjp)]
        exact strictSorted_getElem_lt hsort.1 hi_len hj_len hij
  refine ⟨hsorted, ?_⟩
  intro x hx
  rcases List.getElem_of_mem hx with ⟨i, hi_len, rfl⟩
  rw [List.length_set] at hi_len
  by_cases hip : i = p
  · subst i; rw [List.getElem_set_self]; exact hsep_in
  · rw [List.getElem_set_ne (Ne.symm hip)]; exact hsort.2 keys[i] (List.getElem_mem hi_len)

theorem branchUpdatePair_spec {cfg : Config} {h : Nat} {lo hi : Option K}
    {keys : List K} {children : List (Node K V)}
    {p : Nat} {newL newR : Node K V} {newSep : K}
    (hlen : keys.length + 1 = children.length)
    (hmax : keys.length ≤ cfg.branchCap)
    (hsort : BoundedSorted lo hi keys)
    (hch : ∀ i (hi_c : i < children.length),
      WFNode cfg false h (childLo lo keys i) (childHi hi keys i) children[i])
    (hp : p < keys.length)
    (hsep : InBounds (childLo lo keys p) (childHi hi keys (p + 1)) newSep)
    (hnewL : WFNode cfg false h (childLo lo keys p) (some newSep) newL)
    (hnewR : WFNode cfg false h (some newSep) (childHi hi keys (p + 1)) newR) :
    WeakNode cfg (h + 1) lo hi (branchUpdatePair keys children p newL newSep newR) ∧
    (branchUpdatePair keys children p newL newSep newR).nodeLen = keys.length ∧
    (branchUpdatePair keys children p newL newSep newR).toList =
      (children.take p).flatMap Node.toList ++
      (newL.toList ++ newR.toList) ++
      (children.drop (p + 2)).flatMap Node.toList := by
  unfold branchUpdatePair
  have hsort' := boundedSorted_set_at hsort hp hsep (strictLo_of_wfNode_hi hnewL)
  have hch' : ∀ i (hi_c : i < ((children.set p newL).set (p + 1) newR).length),
      WFNode cfg false h (childLo lo (keys.set p newSep) i)
        (childHi hi (keys.set p newSep) i) ((children.set p newL).set (p + 1) newR)[i] := by
    intro i hi_c
    rw [List.length_set, List.length_set] at hi_c
    by_cases hip : i = p
    · subst i
      rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      have hlo_eq : childLo lo (keys.set p newSep) p = childLo lo keys p := by
        cases p with
        | zero => rfl
        | succ p' =>
          simp only [childLo_succ]
          rw [List.getElem?_set_ne (by omega : p' + 1 ≠ p')]
      have hhi_eq : childHi hi (keys.set p newSep) p = some newSep := by
        unfold childHi; rw [List.getElem?_set_self hp]
      rw [hlo_eq, hhi_eq]
      exact hnewL
    · by_cases hip1 : i = p + 1
      · subst i
        rw [List.getElem_set_self]
        have hlo_eq : childLo lo (keys.set p newSep) (p + 1) = some newSep := by
          simp only [childLo_succ, List.getElem?_set_self hp]
        have hhi_eq : childHi hi (keys.set p newSep) (p + 1) = childHi hi keys (p + 1) := by
          unfold childHi; rw [List.getElem?_set_ne (by omega)]
        rw [hlo_eq, hhi_eq]
        exact hnewR
      · rw [List.getElem_set_ne (Ne.symm hip1), List.getElem_set_ne (Ne.symm hip)]
        have hlo_eq : childLo lo (keys.set p newSep) i = childLo lo keys i := by
          cases i with
          | zero => rfl
          | succ i' =>
            simp only [childLo_succ]
            rw [List.getElem?_set_ne (by omega : p ≠ i')]
        have hhi_eq : childHi hi (keys.set p newSep) i = childHi hi keys i := by
          unfold childHi; rw [List.getElem?_set_ne (by omega)]
        rw [hlo_eq, hhi_eq]
        exact hch i hi_c
  refine ⟨WeakNode.branch (by simp; omega) (by simp; omega) hsort' hch', by simp [Node.nodeLen], ?_⟩
  have hlist_eq : (children.set p newL).set (p + 1) newR =
      children.take p ++ newL :: newR :: children.drop (p + 2) := by
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      have htk : (children.take p).length = p := by simp; omega
      by_cases hlt : j < p
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_append_left (by omega), List.getElem_take]
      · by_cases heq : j = p
        · subst j
          rw [List.getElem_set_ne (by omega), List.getElem_set_self,
              List.getElem_append_right (by omega)]
          have hsub : p - (children.take p).length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
        · by_cases heq1 : j = p + 1
          · subst j
            rw [List.getElem_set_self, List.getElem_append_right (by omega)]
            have hsub : p + 1 - (children.take p).length = 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
          · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
                List.getElem_append_right (by omega)]
            have hsub : j - (children.take p).length = (j - 2 - p) + 2 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
            congr 1; omega
  simp only [Node.toList]
  rw [hlist_eq, List.flatMap_append, List.flatMap_cons, List.flatMap_cons]
  simp only [List.append_assoc]

/-- Remove separator `keys[p]` and replace `(children[p], children[p + 1])` with `merged`. -/
def branchMergePair (keys : List K) (children : List (Node K V))
    (p : Nat) (merged : Node K V) : Node K V :=
  .branch (keys.take p ++ keys.drop (p + 1))
          (children.take p ++ merged :: children.drop (p + 2))

theorem boundedSorted_remove_at {lo hi : Option K} {keys : List K} {p : Nat}
    (hsort : BoundedSorted lo hi keys) (hp : p < keys.length) :
    BoundedSorted lo hi (keys.take p ++ keys.drop (p + 1)) := by
  have h1 : keys.take p ++ keys[p] :: keys.drop (p + 1) = keys := by
    have htd := List.take_append_drop p keys
    rw [List.drop_eq_getElem_cons hp] at htd
    exact htd
  have hss : StrictSorted (keys.take p ++ keys.drop (p + 1)) := by
    rw [strictSorted_append]
    refine ⟨strictSorted_take p hsort.1, strictSorted_drop (p + 1) hsort.1, ?_⟩
    intro x hx y hy
    rcases List.getElem_of_mem hx with ⟨i, hi_len, rfl⟩
    rcases List.getElem_of_mem hy with ⟨j, hj_len, rfl⟩
    have hi_k : i < keys.length := by simp at hi_len; omega
    have hj_k : p + 1 + j < keys.length := by simp at hj_len; omega
    rw [List.getElem_take, List.getElem_drop]
    exact strictSorted_getElem_lt hsort.1 hi_k hj_k (by simp at hi_len; omega)
  refine ⟨hss, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hsort.2 x (List.mem_of_mem_take hx)
  · exact hsort.2 x (List.mem_of_mem_drop hx)

theorem branchMergePair_spec {cfg : Config} {h : Nat} {lo hi : Option K}
    {keys : List K} {children : List (Node K V)}
    {p : Nat} {merged : Node K V}
    (hlen : keys.length + 1 = children.length)
    (hmax : keys.length ≤ cfg.branchCap)
    (hsort : BoundedSorted lo hi keys)
    (hch : ∀ i (hi_c : i < children.length),
      WFNode cfg false h (childLo lo keys i) (childHi hi keys i) children[i])
    (hp : p < keys.length)
    (hmerged : WFNode cfg false h (childLo lo keys p) (childHi hi keys (p + 1)) merged) :
    WeakNode cfg (h + 1) lo hi (branchMergePair keys children p merged) ∧
    (branchMergePair keys children p merged).nodeLen = keys.length - 1 ∧
    (branchMergePair keys children p merged).toList =
      (children.take p).flatMap Node.toList ++
      merged.toList ++
      (children.drop (p + 2)).flatMap Node.toList := by
  unfold branchMergePair
  let keys' := keys.take p ++ keys.drop (p + 1)
  let children' := children.take p ++ merged :: children.drop (p + 2)
  have hk'_len : keys'.length = keys.length - 1 := by simp [keys']; omega
  have hc'_len : children'.length = children.length - 1 := by simp [children']; omega
  have htk_k : (keys.take p).length = p := by simp; omega
  have htk_c : (children.take p).length = p := by simp; omega
  have hsort' := boundedSorted_remove_at hsort hp
  have hch' : ∀ i (hi_c : i < children'.length),
      WFNode cfg false h (childLo lo keys' i) (childHi hi keys' i) children'[i] := by
    intro i hi_c
    by_cases hlt : i < p
    · have hget : children'[i] = children[i] := by
        simp only [children']; rw [List.getElem_append_left (by omega), List.getElem_take]
      have hlo_eq : childLo lo keys' i = childLo lo keys i := by
        cases i with
        | zero => rfl
        | succ i' =>
          simp only [childLo_succ, keys']
          rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
      have hhi_eq : childHi hi keys' i = childHi hi keys i := by
        unfold childHi
        simp only [keys']
        rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
      rw [hget, hlo_eq, hhi_eq]
      exact hch i (by omega)
    · by_cases heq : i = p
      · subst i
        have hget : children'[p] = merged := by
          simp only [children']; rw [List.getElem_append_right (by omega)]
          have hsub : p - (children.take p).length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
        have hlo_eq : childLo lo keys' p = childLo lo keys p := by
          cases p with
          | zero => rfl
          | succ p' =>
            simp only [childLo_succ, keys']
            rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
        have hhi_eq : childHi hi keys' p = childHi hi keys (p + 1) := by
          unfold childHi
          simp only [keys']
          rw [List.getElem?_append_right (by omega)]
          have hsub : p - (keys.take p).length = 0 := by omega
          rw [hsub, List.getElem?_drop, Nat.add_zero]
        rw [hget, hlo_eq, hhi_eq]
        exact hmerged
      · have hgt : p < i := by omega
        have hi1_c : i + 1 < children.length := by omega
        have hget : children'[i] = children[i + 1] := by
          simp only [children']; rw [List.getElem_append_right (by omega)]
          have hsub : i - (children.take p).length = (i - 1 - p) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
          congr 1; omega
        have hlo_eq : childLo lo keys' i = childLo lo keys (i + 1) := by
          have hi_ne : i ≠ 0 := by omega
          unfold childLo
          rw [if_neg hi_ne, if_neg (by omega : i + 1 ≠ 0)]
          simp only [keys']
          rw [List.getElem?_append_right (by omega), List.getElem?_drop]
          congr 1; omega
        have hhi_eq : childHi hi keys' i = childHi hi keys (i + 1) := by
          unfold childHi
          simp only [keys']
          rw [List.getElem?_append_right (by omega), List.getElem?_drop]
          have heq_idx : p + 1 + (i - (keys.take p).length) = i + 1 := by omega
          rw [heq_idx]
        rw [hget, hlo_eq, hhi_eq]
        exact hch (i + 1) hi1_c
  refine ⟨WeakNode.branch (by change keys'.length + 1 = children'.length; omega)
    (by change keys'.length ≤ cfg.branchCap; omega) hsort' hch', hk'_len, ?_⟩
  simp only [Node.toList, children', List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-! ## Child Underflow Rebalancing Inside a Parent `BranchNode` (`src/remove.rs`) -/

/-- Models `rebalance_leaf` / `rebalance_branch` inside parent `(keys, children)` after
    replacing `children[idx]` with `c'` (which is either `WFNode` or has `nodeLen = minAt h - 1`). -/
def fixBranchAfterRemove (cfg : Config) (hChild : Nat)
    (keys : List K) (children : List (Node K V)) (idx : Nat) (c' : Node K V) : Node K V :=
  if c'.nodeLen ≥ cfg.minAt hChild then
    .branch keys (children.set idx c')
  else
    let children1 := children.set idx c'
    let canRight := decide (idx < keys.length) &&
      match children1[idx + 1]? with | some r => decide (r.nodeLen > cfg.minAt hChild) | none => false
    let canLeft := decide (0 < idx) &&
      match children1[idx - 1]? with | some l => decide (l.nodeLen > cfg.minAt hChild) | none => false
    -- Exact priority order of `src/remove.rs`:
    -- 1. Borrow/rotate from right sibling if it has > min
    if canRight then
      match keys[idx]?, children1[idx + 1]? with
      | some sep, some right =>
          match rebalancePair cfg c' sep right with
          | .two l' sep' r' => branchUpdatePair keys children1 idx l' sep' r'
          | .one m => branchMergePair keys children1 idx m
      | _, _ => .branch keys children1
    -- 2. Borrow/rotate from left sibling if it has > min
    else if canLeft then
      let p := idx - 1
      match keys[p]?, children1[p]? with
      | some sep, some left =>
          match rebalancePair cfg left sep c' with
          | .two l' sep' r' => branchUpdatePair keys children1 p l' sep' r'
          | .one m => branchMergePair keys children1 p m
      | _, _ => .branch keys children1
    -- 3. Merge with left sibling if `idx > 0`, else merge with right sibling (`idx = 0`)
    else if 0 < idx then
      let p := idx - 1
      match keys[p]?, children1[p]? with
      | some sep, some left =>
          match rebalancePair cfg left sep c' with
          | .two l' sep' r' => branchUpdatePair keys children1 p l' sep' r'
          | .one m => branchMergePair keys children1 p m
      | _, _ => .branch keys children1
    else
      match keys[0]?, children1[1]? with
      | some sep, some right =>
          match rebalancePair cfg c' sep right with
          | .two l' sep' r' => branchUpdatePair keys children1 0 l' sep' r'
          | .one m => branchMergePair keys children1 0 m
      | _, _ => .branch keys children1

omit [LinOrd K] in
/-- Helper: decomposing `children.flatMap Node.toList` around an adjacent pair `(p, p + 1)`. -/
theorem flatMap_split_pair {children : List (Node K V)} {p : Nat} (hp : p + 1 < children.length) :
    children.flatMap Node.toList =
      (children.take p).flatMap Node.toList ++
      (children[p].toList ++ children[p + 1].toList) ++
      (children.drop (p + 2)).flatMap Node.toList := by
  have h1 : children = children.take p ++ children[p] :: children[p + 1] :: children.drop (p + 2) := by
    have htd := List.take_append_drop p children
    have hd1 : children.drop p = children[p] :: children.drop (p + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have hd2 : children.drop (p + 1) = children[p + 1] :: children.drop (p + 2) :=
      List.drop_eq_getElem_cons hp
    rw [hd1, hd2] at htd
    exact htd.symm
  have h2 := congrArg (List.flatMap Node.toList) h1
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, ← List.append_assoc,
      ← List.append_assoc, List.append_assoc ((children.take p).flatMap Node.toList)] at h2
  exact h2

omit [LinOrd K] in
/-- Helper: replacing `children[idx]` with `c'` gives a list with expected `flatMap`. -/
theorem flatMap_set_at {children : List (Node K V)} {idx : Nat} {c' : Node K V}
    (hidx : idx < children.length) :
    (children.set idx c').flatMap Node.toList =
      (children.take idx).flatMap Node.toList ++
      c'.toList ++
      (children.drop (idx + 1)).flatMap Node.toList := by
  have h1 : children.set idx c' = children.take idx ++ c' :: children.drop (idx + 1) := by
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      have htk : (children.take idx).length = idx := by simp; omega
      by_cases hlt : j < idx
      · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega), List.getElem_take]
      · by_cases heq : j = idx
        · subst j
          rw [List.getElem_set_self, List.getElem_append_right (by omega)]
          have hsub : idx - (children.take idx).length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
        · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega)]
          have hsub : j - (children.take idx).length = (j - 1 - idx) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
          congr 1; omega
  have h2 := congrArg (List.flatMap Node.toList) h1
  rw [List.flatMap_append, List.flatMap_cons, ← List.append_assoc] at h2
  exact h2

/-- Helper: applying `rebalancePair` at slot `p` (where either `p = idx` or `p + 1 = idx`)
    produces a `WeakNode` whose `nodeLen ≥ keys.length - 1` and preserves `toList`. -/
theorem applyPairRebalance_spec {cfg : Config} {hChild : Nat} {lo hi : Option K}
    {keys : List K} {children : List (Node K V)} {idx p : Nat} {c' : Node K V}
    (hlen : keys.length + 1 = children.length)
    (hmax : keys.length ≤ cfg.branchCap)
    (hsort : BoundedSorted lo hi keys)
    (hch : ∀ i (hi_c : i < children.length),
      WFNode cfg false hChild (childLo lo keys i) (childHi hi keys i) children[i])
    (hidx_c : idx < children.length)
    (hc'_weak : WeakNode cfg hChild (childLo lo keys idx) (childHi hi keys idx) c')
    (hc'_len : c'.nodeLen = cfg.minAt hChild - 1)
    (hp : p < keys.length)
    (hp_case : p = idx ∨ p + 1 = idx) :
    let children1 := children.set idx c'
    let left := children1[p]'(by simp [children1]; omega)
    let right := children1[p + 1]'(by simp [children1]; omega)
    let sep := keys[p]
    let res :=
      match rebalancePair cfg left sep right with
      | .two l' sep' r' => branchUpdatePair keys children1 p l' sep' r'
      | .one m => branchMergePair keys children1 p m
    WeakNode cfg (hChild + 1) lo hi res ∧
    keys.length - 1 ≤ res.nodeLen ∧
    res.toList =
      (children.take idx).flatMap Node.toList ++
      c'.toList ++
      (children.drop (idx + 1)).flatMap Node.toList := by
  dsimp only
  let children1 := children.set idx c'
  have hc1_len : children1.length = children.length := List.length_set
  have hp_c : p < children1.length := by omega
  have hp1_c : p + 1 < children1.length := by omega
  let left := children1[p]'hp_c
  let right := children1[p + 1]'hp1_c
  let sep := keys[p]
  -- Bounds for `sep` within `[childLo lo keys p, childHi hi keys (p + 1))`
  have hsep_in : InBounds (childLo lo keys p) (childHi hi keys (p + 1)) sep := by
    constructor
    · cases p with
      | zero => exact (hsort.2 keys[0] (List.getElem_mem hp)).1
      | succ p' =>
        rw [childLo_succ_lt lo (by omega : p' < keys.length)]
        exact le_of_lt (strictSorted_getElem_lt hsort.1 (by omega) hp (by omega))
    · by_cases hlt : p + 1 < keys.length
      · rw [childHi_lt hi hlt]
        exact strictSorted_getElem_lt hsort.1 hp hlt (by omega)
      · have heq : p + 1 = keys.length := by omega
        rw [heq, childHi_end]
        exact (hsort.2 keys[p] (List.getElem_mem hp)).2
  -- Show `left` and `right` satisfy `WeakNode` and `hmin_case`
  have hl_hi : childHi hi keys p = some sep := childHi_lt hi hp
  have hr_lo : childLo lo keys (p + 1) = some sep := childLo_succ_lt lo hp
  have hl_weak : WeakNode cfg hChild (childLo lo keys p) (some sep) left := by
    rcases hp_case with hpeq | hpeq
    · have hget : left = c' := by simp [left, children1, hpeq]
      rw [hget, ← hl_hi, hpeq]; exact hc'_weak
    · have hget : left = children[p]'(by omega) := by
        simp only [left, children1]; rw [List.getElem_set_ne (by omega)]
      rw [hget, ← hl_hi]; exact (hch p (by omega)).toWeak
  have hr_weak : WeakNode cfg hChild (some sep) (childHi hi keys (p + 1)) right := by
    rcases hp_case with hpeq | hpeq
    · have hget : right = children[p + 1]'(by omega) := by
        simp only [right, children1]; rw [List.getElem_set_ne (by omega)]
      rw [hget, ← hr_lo]; exact (hch (p + 1) (by omega)).toWeak
    · have hget : right = c' := by simp [right, children1, hpeq]
      rw [hget, ← hr_lo, hpeq]; exact hc'_weak
  have hmin_case :
      (left.nodeLen = cfg.minAt hChild - 1 ∧ cfg.minAt hChild ≤ right.nodeLen) ∨
      (cfg.minAt hChild ≤ left.nodeLen ∧ right.nodeLen = cfg.minAt hChild - 1) := by
    rcases hp_case with hpeq | hpeq
    · left
      have h1 : left = c' := by simp [left, children1, hpeq]
      have h2 : right = children[p + 1]'(by omega) := by
        simp only [right, children1]; rw [List.getElem_set_ne (by omega)]
      rw [h1, h2]
      exact ⟨hc'_len, by simpa using (hch (p + 1) (by omega)).nodeLen_ge_min⟩
    · right
      have h1 : left = children[p]'(by omega) := by
        simp only [left, children1]; rw [List.getElem_set_ne (by omega)]
      have h2 : right = c' := by simp [right, children1, hpeq]
      rw [h1, h2]
      exact ⟨by simpa using (hch p (by omega)).nodeLen_ge_min, hc'_len⟩
  have hpair := rebalancePair_spec hl_weak hr_weak hsep_in hmin_case
  -- Also note `children1` outside `{p, p + 1}` matches `children` so `hch` still holds there.
  --Wait: `branchUpdatePair_spec` and `branchMergePair_spec` take `hch` for ALL `i` of `children1`!
  -- Actually we can pass `children` (not `children1`) because `branchUpdatePair` and `branchMergePair`
  -- overwrite BOTH `p` and `p + 1`, so `branchUpdatePair keys children1 p = branchUpdatePair keys children p`
  -- and `branchMergePair keys children1 p = branchMergePair keys children p`!
  have hupd_eq : ∀ l' sep' r',
      branchUpdatePair keys children1 p l' sep' r' = branchUpdatePair keys children p l' sep' r' := by
    intro l' sep' r'
    unfold branchUpdatePair
    congr 1
    apply List.ext_getElem
    · simp [children1]
    · intro j hj1 hj2
      simp only [children1]
      by_cases hj1' : j = p + 1
      · subst hj1'; simp
      · by_cases hj0' : j = p
        · subst hj0'; rw [List.getElem_set_ne (by omega), List.getElem_set_self,
                          List.getElem_set_ne (by omega), List.getElem_set_self]
        · have hj_ne_idx : idx ≠ j := by rcases hp_case with rfl | rfl <;> omega
          rw [List.getElem_set_ne (Ne.symm hj1'), List.getElem_set_ne (Ne.symm hj0'),
              List.getElem_set_ne hj_ne_idx,
              List.getElem_set_ne (Ne.symm hj1'), List.getElem_set_ne (Ne.symm hj0')]
  have hmrg_eq : ∀ m,
      branchMergePair keys children1 p m = branchMergePair keys children p m := by
    intro m
    unfold branchMergePair
    congr 1
    have htk : children1.take p = children.take p := by
      apply List.ext_getElem
      · simp [children1]
      · intro j hj1 hj2
        have hlt : j < p := by simp at hj2; omega
        have hj_ne_idx : idx ≠ j := by rcases hp_case with rfl | rfl <;> omega
        simp only [children1, List.getElem_take]
        rw [List.getElem_set_ne hj_ne_idx]
    have hdr : children1.drop (p + 2) = children.drop (p + 2) := by
      apply List.ext_getElem
      · simp [children1]
      · intro j hj1 hj2
        have hj_ne_idx : idx ≠ p + 2 + j := by rcases hp_case with rfl | rfl <;> omega
        simp only [children1, List.getElem_drop]
        rw [List.getElem_set_ne hj_ne_idx]
    rw [htk, hdr]
  have hlist_c1 : (children.take p).flatMap Node.toList ++
      (left.toList ++ right.toList) ++
      (children.drop (p + 2)).flatMap Node.toList =
      (children.take idx).flatMap Node.toList ++
      c'.toList ++
      (children.drop (idx + 1)).flatMap Node.toList := by
    have htk : children1.take p = children.take p := by
      apply List.ext_getElem
      · simp [children1]
      · intro j _ hj2
        have hlt : j < p := by simp at hj2; omega
        have hj_ne_idx : idx ≠ j := by rcases hp_case with rfl | rfl <;> omega
        simp only [children1, List.getElem_take, List.getElem_set_ne hj_ne_idx]
    have hdr : children1.drop (p + 2) = children.drop (p + 2) := by
      apply List.ext_getElem
      · simp [children1]
      · intro j _ _
        have hj_ne_idx : idx ≠ p + 2 + j := by rcases hp_case with rfl | rfl <;> omega
        simp only [children1, List.getElem_drop, List.getElem_set_ne hj_ne_idx]
    rw [← htk, ← hdr, ← flatMap_split_pair hp1_c]
    exact flatMap_set_at hidx_c
  cases hpr : rebalancePair cfg left sep right with
  | two l' sep' r' =>
    rw [hpr] at hpair
    dsimp only
    rcases hpair with ⟨⟨hsep', hl', hr'⟩, hplist⟩
    rw [hupd_eq]
    have hbu := branchUpdatePair_spec hlen hmax hsort hch hp hsep' hl' hr'
    refine ⟨hbu.1, by omega, ?_⟩
    rw [hbu.2.2, ← hlist_c1]
    simpa [PairRes.toList] using congrArg (fun x =>
      (children.take p).flatMap Node.toList ++ x ++ (children.drop (p + 2)).flatMap Node.toList)
      hplist
  | one m =>
    rw [hpr] at hpair
    dsimp only
    rcases hpair with ⟨hm', hplist⟩
    rw [hmrg_eq]
    have hbm := branchMergePair_spec hlen hmax hsort hch hp hm'
    refine ⟨hbm.1, by omega, ?_⟩
    rw [hbm.2.2, ← hlist_c1]
    simpa [PairRes.toList] using congrArg (fun x =>
      (children.take p).flatMap Node.toList ++ x ++ (children.drop (p + 2)).flatMap Node.toList)
      hplist

theorem fixBranchAfterRemove_spec {cfg : Config} {isRoot : Bool} {hChild : Nat}
    {lo hi : Option K} {keys : List K} {children : List (Node K V)}
    {idx : Nat} {c' : Node K V}
    (hlen : keys.length + 1 = children.length)
    (hmin : (if isRoot then 1 else cfg.branchMin) ≤ keys.length)
    (hmax : keys.length ≤ cfg.branchCap)
    (hsort : BoundedSorted lo hi keys)
    (hch : ∀ i (hi_c : i < children.length),
      WFNode cfg false hChild (childLo lo keys i) (childHi hi keys i) children[i])
    (hidx_c : idx < children.length)
    (hc'_weak : WeakNode cfg hChild (childLo lo keys idx) (childHi hi keys idx) c')
    (hc'_len : cfg.minAt hChild - 1 ≤ c'.nodeLen) :
    let res := fixBranchAfterRemove cfg hChild keys children idx c'
    WeakNode cfg (hChild + 1) lo hi res ∧
    keys.length - 1 ≤ res.nodeLen ∧
    res.toList =
      (children.take idx).flatMap Node.toList ++
      c'.toList ++
      (children.drop (idx + 1)).flatMap Node.toList := by
  dsimp only
  unfold fixBranchAfterRemove
  by_cases hok : c'.nodeLen ≥ cfg.minAt hChild
  · rw [if_pos hok]
    have hc'_wf : WFNode cfg false hChild (childLo lo keys idx) (childHi hi keys idx) c' :=
      hc'_weak.toWF (by simpa using hok)
    have hch' : ∀ i (hi_c : i < (children.set idx c').length),
        WFNode cfg false hChild (childLo lo keys i) (childHi hi keys i) (children.set idx c')[i] := by
      intro i hi_c
      rw [List.length_set] at hi_c
      by_cases hi_idx : i = idx
      · subst hi_idx; rw [List.getElem_set_self]; exact hc'_wf
      · rw [List.getElem_set_ne (Ne.symm hi_idx)]; exact hch i hi_c
    refine ⟨WeakNode.branch (by simp; omega) hmax hsort hch', by simp [Node.nodeLen], ?_⟩
    simpa [Node.toList] using flatMap_set_at hidx_c
  · rw [if_neg hok]
    have hc'_exact : c'.nodeLen = cfg.minAt hChild - 1 := by omega
    have hkeys_pos : 0 < keys.length := by
      cases isRoot <;> simp at hmin
      · have := cfg.branchMin_ge_one; omega
      · omega
    let children1 := children.set idx c'
    have hc1_len : children1.length = children.length := List.length_set
    let canRight := decide (idx < keys.length) &&
      match children1[idx + 1]? with | some r => decide (r.nodeLen > cfg.minAt hChild) | none => false
    let canLeft := decide (0 < idx) &&
      match children1[idx - 1]? with | some l => decide (l.nodeLen > cfg.minAt hChild) | none => false
    by_cases h1 : canRight = true
    · rw [if_pos h1]
      have hidx_lt : idx < keys.length := by
        simp only [canRight, Bool.and_eq_true, decide_eq_true_eq] at h1
        exact h1.1
      have hkp : keys[idx]? = some keys[idx] := List.getElem?_eq_getElem hidx_lt
      have hcp : children1[idx + 1]? = some (children1[idx + 1]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      rw [hkp, hcp]
      have hspec := applyPairRebalance_spec hlen hmax hsort hch hidx_c hc'_weak hc'_exact hidx_lt (Or.inl rfl)
      dsimp only at hspec ⊢
      have hself : (children.set idx c')[idx]'(by simp; omega) = c' := by simp
      rw [hself] at hspec
      exact hspec
    · rw [if_neg h1]
      by_cases h2 : canLeft = true
      · rw [if_pos h2]
        have hidx_pos : 0 < idx := by
          simp only [canLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
          exact h2.1
        have hp : idx - 1 < keys.length := by omega
        have hkp : keys[idx - 1]? = some keys[idx - 1] := List.getElem?_eq_getElem hp
        have hcp : children1[idx - 1]? = some (children1[idx - 1]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        dsimp only
        rw [hkp, hcp]
        have hspec := applyPairRebalance_spec hlen hmax hsort hch hidx_c hc'_weak hc'_exact hp
          (Or.inr (by omega))
        dsimp only at hspec ⊢
        have hidx_eq : idx - 1 + 1 = idx := by omega
        have hself : (children.set idx c')[idx - 1 + 1]'(by simp; omega) = c' := by
          simp only [hidx_eq, List.getElem_set_self]
        rw [hself] at hspec
        exact hspec
      · rw [if_neg h2]
        by_cases hpos : 0 < idx
        · rw [if_pos hpos]
          have hp : idx - 1 < keys.length := by omega
          have hkp : keys[idx - 1]? = some keys[idx - 1] := List.getElem?_eq_getElem hp
          have hcp : children1[idx - 1]? = some (children1[idx - 1]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          dsimp only
          rw [hkp, hcp]
          have hspec := applyPairRebalance_spec hlen hmax hsort hch hidx_c hc'_weak hc'_exact hp
            (Or.inr (by omega))
          dsimp only at hspec ⊢
          have hidx_eq : idx - 1 + 1 = idx := by omega
          have hself : (children.set idx c')[idx - 1 + 1]'(by simp; omega) = c' := by
            simp only [hidx_eq, List.getElem_set_self]
          rw [hself] at hspec
          exact hspec
        · rw [if_neg hpos]
          have hidx0 : idx = 0 := by omega
          subst hidx0
          have hkp : keys[0]? = some keys[0] := List.getElem?_eq_getElem hkeys_pos
          have hcp : children1[1]? = some (children1[1]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          rw [hkp, hcp]
          have hspec := applyPairRebalance_spec hlen hmax hsort hch hidx_c hc'_weak hc'_exact
            hkeys_pos (Or.inl rfl)
          dsimp only at hspec ⊢
          have hself : (children.set 0 c')[0]'(by simp; omega) = c' := by simp
          rw [hself] at hspec
          exact hspec

/-! ## Recursive Node Removal and Top-Level `Tree.remove` / `popFirst` / `popLast` -/

set_option linter.unusedVariables false in
/-- Recursive B+ tree deletion matching `src/remove.rs`. -/
def Node.remove (cfg : Config) : Nat → Node K V → K → Node K V
  | _, .leaf entries, k => .leaf (leafRemoveAt entries k)
  | h + 1, .branch keys children, k =>
      let idx := searchBranchChild keys k
      match hget : children[idx]? with
      | some c =>
          let c' := c.remove cfg h k
          fixBranchAfterRemove cfg h keys children idx c'
      | none => .branch keys children
  | 0, .branch keys children, _ => .branch keys children
termination_by _ n _ => sizeOf n
decreasing_by
  have hmem : c ∈ children := List.mem_of_getElem? hget
  have hsz : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hmem
  simp [Node.branch.sizeOf_spec]
  omega

/-- Main node-deletion theorem: produces a `WeakNode` whose `nodeLen ≥ old - 1`
    (so non-root nodes drop by at most 1 below `minAt h`) and whose `toList = alistRemove n.toList k`. -/
theorem Node.remove_spec {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V} {k : K}
    (hwf : WFNode cfg isRoot h lo hi n) (hk : InBounds lo hi k) :
    let res := n.remove cfg h k
    WeakNode cfg h lo hi res ∧
    n.nodeLen - 1 ≤ res.nodeLen ∧
    res.toList = alistRemove n.toList k := by
  induction hwf with
  | @leaf isRoot' lo' hi' entries hmin hmax hsort =>
    dsimp only
    rw [Node.remove, leafRemoveAt_eq_alistRemove hsort.1]
    have hlen := alistRemove_length entries k
    refine ⟨WeakNode.leaf (by omega) (alistRemove_boundedSorted hsort),
      by simp [Node.nodeLen]; omega, by simp [Node.toList]⟩
  | @branch isRoot' h' lo' hi' keys children hlen hmin hmax hsort hch ih =>
    dsimp only
    let idx := searchBranchChild keys k
    have hidx_le : idx ≤ keys.length := searchBranchChild_le keys k
    have hidx_c : idx < children.length := by omega
    have hk_child : InBounds (childLo lo' keys idx) (childHi hi' keys idx) k :=
      searchBranchChild_inBounds hsort.1 hk
    have hget_c : children[idx]? = some children[idx] := List.getElem?_eq_getElem hidx_c
    have ⟨hc'_weak, hc'_len, hc'_list⟩ := ih idx hidx_c hk_child
    have hc_min : cfg.minAt h' ≤ children[idx].nodeLen := by
      simpa using (hch idx hidx_c).nodeLen_ge_min
    have ⟨hleft_lt, hright_gt⟩ := branch_entries_around_child hlen hsort hch hidx_c hk_child
    have hflat : (Node.branch keys children).toList =
        (children.take idx).flatMap Node.toList ++
        children[idx].toList ++
        (children.drop (idx + 1)).flatMap Node.toList := by
      simpa [Node.toList] using flatMap_split_at hidx_c
    have halist : alistRemove (Node.branch keys children).toList k =
        (children.take idx).flatMap Node.toList ++
        alistRemove children[idx].toList k ++
        (children.drop (idx + 1)).flatMap Node.toList := by
      rw [hflat, alistRemove_append_left (fun p hp => ne_of_gt (hright_gt p hp)),
          alistRemove_append_right (fun p hp => ne_of_lt (hleft_lt p hp))]
    rw [Node.remove]
    split
    · rename_i c hc
      rw [hget_c] at hc
      injection hc with hc_eq
      subst hc_eq
      have hfix := fixBranchAfterRemove_spec hlen hmin hmax hsort hch hidx_c hc'_weak (by omega)
      refine ⟨hfix.1, by simpa [Node.nodeLen] using hfix.2.1, ?_⟩
      rw [hfix.2.2, halist, hc'_list]
    · rename_i hnone
      rw [hget_c] at hnone
      simp at hnone

/-- Root normalization after deletion: empties an empty leaf root and collapses a 0-key
    root `BranchNode` (`collapse_root` in `src/node/handles.rs`). -/
def Tree.normalizeRoot (n : Node K V) : Tree K V :=
  match n with
  | .leaf [] => ⟨none⟩
  | .branch [] [onlyChild] => ⟨some onlyChild⟩
  | other => ⟨some other⟩

/-- Top-level `Tree.remove` matching `BPlusTreeMap::remove`. -/
def Tree.remove (cfg : Config) (t : Tree K V) (k : K) : Tree K V :=
  match t.root with
  | none => ⟨none⟩
  | some r => Tree.normalizeRoot (r.remove cfg r.height k)

/-- Top-level `Tree.removeEntry` returning the removed `(K, V)` and updated tree. -/
def Tree.removeEntry (cfg : Config) (t : Tree K V) (k : K) : Option (K × V) × Tree K V :=
  (alistGetEntry t.toList k, t.remove cfg k)

theorem Tree.normalizeRoot_spec {cfg : Config} {h : Nat} {n : Node K V}
    (hw : WeakNode cfg h none none n) :
    (Tree.normalizeRoot n).WF cfg ∧ (Tree.normalizeRoot n).toList = n.toList := by
  cases hw with
  | @leaf _ _ entries hmax hsort =>
    cases entries with
    | nil =>
      refine ⟨trivial, by simp [Tree.normalizeRoot, Tree.toList, Node.toList]⟩
    | cons p ps =>
      refine ⟨⟨0, WFNode.leaf (by simp) hmax hsort⟩,
        by simp [Tree.normalizeRoot, Tree.toList, Node.toList]⟩
  | @branch h' _ _ keys children hlen hmax hsort hch =>
    cases keys with
    | nil =>
      cases children with
      | nil => simp at hlen
      | cons c cs =>
        cases cs with
        | nil =>
          have hc0 := hch 0 (by simp)
          have hc_wf : WFNode cfg true h' none none c := by
            have : WFNode cfg false h' none none c := by simpa [childLo, childHi] using hc0
            exact this.toRoot
          refine ⟨⟨h', hc_wf⟩, by simp [Tree.normalizeRoot, Tree.toList, Node.toList]⟩
        | cons _ _ => simp at hlen
    | cons k ks =>
      refine ⟨⟨h' + 1, WFNode.branch hlen (by simp) hmax hsort hch⟩,
        by simp [Tree.normalizeRoot, Tree.toList]⟩

theorem Tree.remove_wf {cfg : Config} {t : Tree K V} (hwf : t.WF cfg) (k : K) :
    (t.remove cfg k).WF cfg := by
  unfold Tree.WF at hwf
  unfold Tree.remove
  cases hroot : t.root with
  | none => exact trivial
  | some r =>
    rw [hroot] at hwf
    rcases hwf with ⟨h, hr⟩
    dsimp only
    rw [hr.height_eq]
    have hrem := (Node.remove_spec (k := k) hr ⟨trivial, trivial⟩).1
    exact (Tree.normalizeRoot_spec hrem).1

theorem Tree.remove_toList {cfg : Config} {t : Tree K V} (hwf : t.WF cfg) (k : K) :
    (t.remove cfg k).toList = alistRemove t.toList k := by
  unfold Tree.WF at hwf
  unfold Tree.remove Tree.toList
  cases hroot : t.root with
  | none => rfl
  | some r =>
    rw [hroot] at hwf
    rcases hwf with ⟨h, hr⟩
    dsimp only
    rw [hr.height_eq]
    have hrem := Node.remove_spec (k := k) hr ⟨trivial, trivial⟩
    have hnorm := (Tree.normalizeRoot_spec hrem.1).2
    simpa [Tree.toList] using hnorm.trans hrem.2.2

theorem Tree.get_remove_self {cfg : Config} {t : Tree K V} (hwf : t.WF cfg) (k : K) :
    (t.remove cfg k).get k = none := by
  rw [Tree.get_eq_alistGet (Tree.remove_wf hwf k), Tree.remove_toList hwf]
  exact alistGet_remove_self (Tree.toList_strictSorted hwf)

theorem Tree.get_remove_ne {cfg : Config} {t : Tree K V} (hwf : t.WF cfg)
    {k k' : K} (hne : k' ≠ k) :
    (t.remove cfg k).get k' = t.get k' := by
  rw [Tree.get_eq_alistGet (Tree.remove_wf hwf k), Tree.remove_toList hwf,
      Tree.get_eq_alistGet hwf]
  exact alistGet_remove_ne hne

/-! ## `popFirst` and `popLast` -/

def Tree.popFirst (cfg : Config) (t : Tree K V) : Option (K × V) × Tree K V :=
  match t.root with
  | none => (none, t)
  | some r =>
      match r.leftmostEntry with
      | none => (none, t)
      | some p => (some p, t.remove cfg p.1)

def Tree.popLast (cfg : Config) (t : Tree K V) : Option (K × V) × Tree K V :=
  match t.root with
  | none => (none, t)
  | some r =>
      match r.rightmostEntry with
      | none => (none, t)
      | some p => (some p, t.remove cfg p.1)

theorem Tree.popFirst_spec {cfg : Config} {t : Tree K V} (hwf : t.WF cfg) :
    (t.popFirst cfg).2.WF cfg ∧
    (t.popFirst cfg).1 = t.toList.head? ∧
    (t.popFirst cfg).2.toList = t.toList.tail := by
  unfold Tree.popFirst
  cases hroot : t.root with
  | none =>
    refine ⟨hwf, by simp [Tree.toList, hroot], by simp [Tree.toList, hroot]⟩
  | some r =>
    have hwf' := hwf
    unfold Tree.WF at hwf'
    rw [hroot] at hwf'
    rcases hwf' with ⟨h, hr⟩
    have hhead := hr.leftmostEntry_eq_head?
    have hne := hr.toList_nonempty
    cases hlist : r.toList with
    | nil => exact absurd hlist hne
    | cons p ps =>
      rw [hlist] at hhead
      simp only [List.head?_cons] at hhead
      dsimp only
      rw [hhead]
      refine ⟨Tree.remove_wf hwf p.1, by simp [Tree.toList, hroot, hlist], ?_⟩
      rw [Tree.remove_toList hwf]
      simp [Tree.toList, hroot, hlist, alistRemove]

theorem alistRemove_last {l : List (K × V)} {p : K × V}
    (hsort : StrictSorted ((l ++ [p]).map Prod.fst)) :
    alistRemove (l ++ [p]) p.1 = l := by
  rw [List.map_append, strictSorted_append] at hsort
  have hlt : ∀ q ∈ l, q.1 ≠ p.1 := fun q hq =>
    ne_of_lt (hsort.2.2 q.1 (List.mem_map_of_mem hq) p.1 (by simp))
  rw [alistRemove_append_right hlt]
  simp [alistRemove]

theorem Tree.popLast_spec {cfg : Config} {t : Tree K V} (hwf : t.WF cfg) :
    (t.popLast cfg).2.WF cfg ∧
    (t.popLast cfg).1 = t.toList.getLast? ∧
    (t.popLast cfg).2.toList = t.toList.dropLast := by
  unfold Tree.popLast
  cases hroot : t.root with
  | none =>
    refine ⟨hwf, by simp [Tree.toList, hroot], by simp [Tree.toList, hroot]⟩
  | some r =>
    have hwf' := hwf
    unfold Tree.WF at hwf'
    rw [hroot] at hwf'
    rcases hwf' with ⟨h, hr⟩
    have hlast := hr.rightmostEntry_eq_getLast?
    have hne := hr.toList_nonempty
    have hgl := List.getLast?_eq_some_getLast hne
    rw [hgl] at hlast
    dsimp only
    rw [hlast]
    let p := r.toList.getLast hne
    have hsplit : r.toList.dropLast ++ [p] = r.toList := list_dropLast_append_getLast hne
    refine ⟨Tree.remove_wf hwf p.1, by simp [Tree.toList, hroot, hgl, p], ?_⟩
    rw [Tree.remove_toList hwf]
    have htl : t.toList = r.toList := by simp [Tree.toList, hroot]
    rw [htl]
    have hss : StrictSorted ((r.toList.dropLast ++ [p]).map Prod.fst) := by
      rw [hsplit]; exact hr.toList_boundedSorted.1
    have hrem := alistRemove_last hss
    rw [hsplit] at hrem
    exact hrem

end Remove

end BPlusTree
