import BPlusTree.Bulk

/-!
# Range Search Pruning and Double-Ended Leaf-Chain Cursor Verification

Models `src/range.rs` and `src/node/cursor.rs`:
1. **Leaf-chain projection**: `Node.leaves` extracts the left-to-right leaf list and
   `Node.leaves_flatten` proves `n.leaves.flatten = n.toList`.
2. **Pruned range scan (`Node.range` / `Tree.range`)**: uses `Bound K` (`unbounded`,
   `included`, `excluded`), skips subtrees outside `[lo, hi]` using branch separator keys,
   and slices leaf arrays with `searchLeafStart` / `searchLeafEnd`.
   Proves `Tree.range_eq_alistRange`: `t.range lo hi = alistRange lo hi t.toList`.
3. **Double-ended leaf-chain cursor (`LeafCursor`)**: models `RawCursor` (`frontLeaf`,
   `frontIdx`, `backLeaf`, `backIdx`) with both `next` and `nextBack`.
   Proves `LeafCursor.ofTree_spec`, `LeafCursor.next_spec`, `LeafCursor.nextBack_spec`,
   and `LeafCursor.runOps_spec` (arbitrary interleavings of `next` and `nextBack` match
   front/back pops of `remaining`).
-/

namespace BPlusTree

section Range

variable {K V : Type} [LinOrd K]

/-! ## Leaf-Chain Projection -/

/-- Left-to-right list of leaf entry arrays (models the doubly-linked leaf chain). -/
def Node.leaves : Node K V → List (List (K × V))
  | .leaf entries => [entries]
  | .branch _ children => children.flatMap Node.leaves

omit [LinOrd K] in
theorem Node.leaves_flatten (n : Node K V) : n.leaves.flatten = n.toList := by
  match n with
  | .leaf entries => simp [Node.leaves, Node.toList]
  | .branch _ children =>
    simp only [Node.leaves, Node.toList]
    have hflat : ∀ cs : List (Node K V),
        (∀ c ∈ cs, c.leaves.flatten = c.toList) →
        (cs.flatMap Node.leaves).flatten = cs.flatMap Node.toList := by
      intro cs hcs
      induction cs with
      | nil => rfl
      | cons c rest ih =>
        simp only [List.flatMap_cons, List.flatten_append]
        rw [hcs c (List.mem_cons_self ..), ih (fun x hx => hcs x (List.mem_cons_of_mem c hx))]
    apply hflat
    intro c hc
    have hsz : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hc
    exact Node.leaves_flatten c
termination_by sizeOf n
decreasing_by
  simp [Node.branch.sizeOf_spec]
  omega

theorem WFNode.leaves_nonempty {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V} (hwf : WFNode cfg isRoot h lo hi n) :
    ∀ lf ∈ n.leaves, lf ≠ [] := by
  induction hwf with
  | @leaf isRoot' _ _ entries hmin _ _ =>
    intro lf hlf
    simp only [Node.leaves, List.mem_singleton] at hlf
    subst hlf
    intro hemp; rw [hemp] at hmin
    cases isRoot' <;> simp at hmin
    have := cfg.leafMin_ge_one; omega
  | @branch _ _ _ _ keys children _ _ _ _ _ ih =>
    intro lf hlf
    simp only [Node.leaves, List.mem_flatMap] at hlf
    rcases hlf with ⟨c, hc, hlf_c⟩
    rcases List.getElem_of_mem hc with ⟨i, hi_c, rfl⟩
    exact ih i hi_c lf hlf_c

theorem WFNode.leaves_ne_nil {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V} (hwf : WFNode cfg isRoot h lo hi n) :
    n.leaves ≠ [] := by
  intro h0
  have hne := hwf.toList_nonempty
  rw [← Node.leaves_flatten, h0] at hne
  exact hne rfl

/-! ## Range Bound Helpers and Pruned Tree Range Query (`src/range.rs`) -/

/-- Check if `Bound K` lower bound permits any key `< sep`. -/
def loAllowsLt (lo : Bound K) (sep : K) : Bool :=
  match lo with
  | .unbounded => true
  | .included k => decide (k < sep)
  | .excluded k => decide (k < sep)

/-- Check if `Bound K` upper bound permits any key `≥ sep`. -/
def hiAllowsGe (hi : Bound K) (sep : K) : Bool :=
  match hi with
  | .unbounded => true
  | .included k => decide (sep ≤ k)
  | .excluded k => decide (sep < k)

theorem not_satisfiesLo_of_lt_lo {lo : Bound K} {sep x : K}
    (hno : loAllowsLt lo sep = false) (hx : x < sep) :
    satisfiesLo lo x = false := by
  cases lo with
  | unbounded => simp [loAllowsLt] at hno
  | included k =>
    simp only [loAllowsLt, decide_eq_false_iff_not] at hno
    have hge : sep ≤ k := le_of_not_lt hno
    have hlt : x < k := lt_of_lt_of_le hx hge
    simp [satisfiesLo, not_le_of_lt hlt]
  | excluded k =>
    simp only [loAllowsLt, decide_eq_false_iff_not] at hno
    have hge : sep ≤ k := le_of_not_lt hno
    have hlt : x < k := lt_of_lt_of_le hx hge
    simp [satisfiesLo, lt_asymm hlt]

theorem not_satisfiesHi_of_ge_hi {hi : Bound K} {sep x : K}
    (hno : hiAllowsGe hi sep = false) (hx : sep ≤ x) :
    satisfiesHi hi x = false := by
  cases hi with
  | unbounded => simp [hiAllowsGe] at hno
  | included k =>
    simp only [hiAllowsGe, decide_eq_false_iff_not] at hno
    have hlt : k < sep := lt_of_not_le hno
    have hlt' : k < x := lt_of_lt_of_le hlt hx
    simp [satisfiesHi, not_le_of_lt hlt']
  | excluded k =>
    simp only [hiAllowsGe, decide_eq_false_iff_not] at hno
    have hle : k ≤ sep := le_of_not_lt hno
    have hle' : k ≤ x := le_trans hle hx
    simp [satisfiesHi, not_lt_of_le hle']

/-- Index of first entry in a sorted leaf satisfying lower bound `lo`. -/
def searchLeafStart (lo : Bound K) (entries : List (K × V)) : Nat :=
  match entries with
  | [] => 0
  | p :: ps => if satisfiesLo lo p.1 then 0 else 1 + searchLeafStart lo ps

/-- Exclusive end index in a sorted leaf of entries satisfying upper bound `hi`. -/
def searchLeafEnd (hi : Bound K) (entries : List (K × V)) : Nat :=
  match entries with
  | [] => 0
  | p :: ps => if satisfiesHi hi p.1 then 1 + searchLeafEnd hi ps else 0

theorem satisfiesLo_mono {lo : Bound K} {a b : K} (hab : a < b)
    (ha : satisfiesLo lo a = true) : satisfiesLo lo b = true := by
  cases lo with
  | unbounded => rfl
  | included k =>
    simp only [satisfiesLo, decide_eq_true_eq] at ha ⊢
    exact le_of_lt (lt_of_le_of_lt ha hab)
  | excluded k =>
    simp only [satisfiesLo, decide_eq_true_eq] at ha ⊢
    exact LinOrd.lt_trans ha hab

theorem satisfiesHi_anti {hi : Bound K} {a b : K} (hab : a < b)
    (hb : satisfiesHi hi b = true) : satisfiesHi hi a = true := by
  cases hi with
  | unbounded => rfl
  | included k =>
    simp only [satisfiesHi, decide_eq_true_eq] at hb ⊢
    exact le_of_lt (lt_of_lt_of_le hab hb)
  | excluded k =>
    simp only [satisfiesHi, decide_eq_true_eq] at hb ⊢
    exact LinOrd.lt_trans hab hb

theorem leafRangeSlice_eq_alistRange {lo hi : Bound K} {entries : List (K × V)}
    (hsort : StrictSorted (entries.map Prod.fst)) :
    (entries.take (searchLeafEnd hi entries)).drop (searchLeafStart lo entries) =
      alistRange lo hi entries := by
  induction entries with
  | nil => rfl
  | cons p ps ih =>
    unfold alistRange
    simp only [List.filter_cons, searchLeafEnd, searchLeafStart]
    cases hhi : satisfiesHi hi p.1 with
    | false =>
      have hps_nil : ps.filter (fun q => satisfiesLo lo q.1 && satisfiesHi hi q.1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq
        have hlt : p.1 < q.1 := hsort.1 q.1 (List.mem_map_of_mem hq)
        cases hq_hi : satisfiesHi hi q.1 with
        | false => simp
        | true =>
          have := satisfiesHi_anti hlt hq_hi
          rw [hhi] at this
          simp at this
      simp [hps_nil]
    | true =>
      cases hlo : satisfiesLo lo p.1 with
      | true =>
        simp only [Bool.true_and, ↓reduceIte]
        have h1 : (p :: ps).take (1 + searchLeafEnd hi ps) = p :: ps.take (searchLeafEnd hi ps) := by
          rw [Nat.add_comm]; rfl
        rw [h1, List.drop_zero]
        have hstart_ps : searchLeafStart lo ps = 0 := by
          cases ps with
          | nil => rfl
          | cons q qs =>
            simp only [searchLeafStart]
            have hq_lo : satisfiesLo lo q.1 = true :=
              satisfiesLo_mono (hsort.1 q.1 (by simp)) hlo
            simp [hq_lo]
        have hih := ih hsort.2
        rw [hstart_ps, List.drop_zero] at hih
        exact congrArg (List.cons p) hih
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have h1 : (p :: ps).take (1 + searchLeafEnd hi ps) = p :: ps.take (searchLeafEnd hi ps) := by
          rw [Nat.add_comm]; rfl
        have h2 : (p :: ps.take (searchLeafEnd hi ps)).drop (1 + searchLeafStart lo ps) =
            (ps.take (searchLeafEnd hi ps)).drop (searchLeafStart lo ps) := by
          rw [Nat.add_comm]; rfl
        rw [h1, h2]
        exact ih hsort.2

mutual

/-- Pruned tree range query matching `src/range.rs`. -/
def Node.range (lo hi : Bound K) : Node K V → List (K × V)
  | .leaf entries =>
      (entries.take (searchLeafEnd hi entries)).drop (searchLeafStart lo entries)
  | .branch keys children =>
      branchRange lo hi keys children

/-- Pruned range traversal across a `BranchNode`'s `(keys, children)` lists. -/
def branchRange (lo hi : Bound K) : List K → List (Node K V) → List (K × V)
  | [], [c] => Node.range lo hi c
  | k :: ks, c :: cs =>
      let leftPart := if loAllowsLt lo k then Node.range lo hi c else []
      let rightPart := if hiAllowsGe hi k then branchRange lo hi ks cs else []
      leftPart ++ rightPart
  | _, _ => []

end

def Tree.range (lo hi : Bound K) (t : Tree K V) : List (K × V) :=
  match t.root with
  | none => []
  | some r => r.range lo hi

theorem alistRange_eq_nil_of_false {lo hi : Bound K} {l : List (K × V)}
    (h : ∀ p ∈ l, (satisfiesLo lo p.1 && satisfiesHi hi p.1) = false) :
    alistRange lo hi l = [] :=
  List.filter_eq_nil_iff.mpr (fun p hp => by simp [h p hp])

theorem branchRange_eq_alistRange {lo hi : Bound K} {flo fhi : Option K} :
    ∀ (keys : List K) (children : List (Node K V)),
      keys.length + 1 = children.length →
      BoundedSorted flo fhi keys →
      (∀ i (hi_c : i < children.length),
        BoundedSorted (childLo flo keys i) (childHi fhi keys i)
          (children[i].toList.map Prod.fst) ∧
        Node.range lo hi children[i] = alistRange lo hi children[i].toList) →
      branchRange lo hi keys children = alistRange lo hi (children.flatMap Node.toList)
  | [], [c], _, _, hch => by
    simp only [branchRange, List.flatMap_singleton]
    exact (hch 0 (by simp)).2
  | [], [], hlen, _, _ => by simp at hlen
  | [], _ :: _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | k :: ks, c :: cs, hlen, hks, hch => by
    have hlen' : ks.length + 1 = cs.length := by simp at hlen; omega
    have hks' : BoundedSorted (some k) fhi ks := by
      refine ⟨hks.1.2, fun x hx => ?_⟩
      exact ⟨le_of_lt (hks.1.1 x hx), (hks.2 x (List.mem_cons_of_mem _ hx)).2⟩
    have hc_spec := hch 0 (by simp)
    have hc_bs : BoundedSorted flo (some k) (c.toList.map Prod.fst) := by
      simpa [childLo, childHi] using hc_spec.1
    have hcs_spec : ∀ i (hi_c : i < cs.length),
        BoundedSorted (childLo (some k) ks i) (childHi fhi ks i)
          (cs[i].toList.map Prod.fst) ∧
        Node.range lo hi cs[i] = alistRange lo hi cs[i].toList := by
      intro i hi_c
      have h1 := hch (i + 1) (by simp; omega)
      simpa [childLo_cons_succ, childHi_cons_succ] using h1
    have hcs_bs : BoundedSorted (some k) fhi ((cs.flatMap Node.toList).map Prod.fst) :=
      flatMap_boundedSorted ks cs hlen' hks' (fun i hi_c => (hcs_spec i hi_c).1)
    have ih := branchRange_eq_alistRange ks cs hlen' hks' hcs_spec
    simp only [branchRange, List.flatMap_cons, alistRange_append]
    congr 1
    · cases hlo_allow : loAllowsLt lo k with
      | true => simpa using hc_spec.2
      | false =>
        symm
        apply alistRange_eq_nil_of_false
        intro p hp
        have hlt : p.1 < k := (hc_bs.2 p.1 (List.mem_map_of_mem hp)).2
        simp [not_satisfiesLo_of_lt_lo hlo_allow hlt]
    · cases hhi_allow : hiAllowsGe hi k with
      | true => simpa using ih
      | false =>
        symm
        apply alistRange_eq_nil_of_false
        intro p hp
        have hge : k ≤ p.1 := (hcs_bs.2 p.1 (List.mem_map_of_mem hp)).1
        simp [not_satisfiesHi_of_ge_hi hhi_allow hge]

theorem Node.range_eq_alistRange {cfg : Config} {isRoot : Bool} {h : Nat}
    {flo fhi : Option K} {n : Node K V} (lo hi : Bound K)
    (hwf : WFNode cfg isRoot h flo fhi n) :
    n.range lo hi = alistRange lo hi n.toList := by
  induction hwf with
  | @leaf _ _ _ entries _ _ hsort =>
    simp only [Node.range, Node.toList]
    exact leafRangeSlice_eq_alistRange hsort.1
  | @branch _ _ _ _ keys children hlen _ _ hsort hch ih =>
    simp only [Node.range, Node.toList]
    exact branchRange_eq_alistRange keys children hlen hsort
      (fun i hi_c => ⟨(hch i hi_c).toList_boundedSorted, ih i hi_c⟩)

/-- Main range theorem: pruned tree range query equals `alistRange lo hi t.toList`. -/
theorem Tree.range_eq_alistRange {cfg : Config} {t : Tree K V}
    (hwf : t.WF cfg) (lo hi : Bound K) :
    t.range lo hi = alistRange lo hi t.toList := by
  unfold Tree.WF at hwf
  unfold Tree.range Tree.toList
  cases hroot : t.root with
  | none => rfl
  | some r =>
    rw [hroot] at hwf
    rcases hwf with ⟨h, hr⟩
    exact Node.range_eq_alistRange lo hi hr

/-! ## Double-Ended Leaf-Chain Cursor (`src/node/cursor.rs`) -/

/-- Exact functional model of `RawCursor<K, V>` in `src/node/cursor.rs` over a leaf chain. -/
structure LeafCursor (K V : Type) where
  leaves : List (List (K × V))
  frontLeaf : Nat
  frontIdx : Nat
  backLeaf : Nat
  backIdx : Nat

namespace LeafCursor

/-- Well-formedness invariant of a `LeafCursor` over a non-empty leaf chain. -/
structure WF (c : LeafCursor K V) : Prop where
  nonemptyLeaves : ∀ lf ∈ c.leaves, lf ≠ []
  frontLeBack : c.frontLeaf ≤ c.backLeaf
  backInBounds : c.backLeaf < c.leaves.length
  frontIdxLe : c.frontIdx ≤ (c.leaves[c.frontLeaf]'(by omega)).length
  backIdxLe : c.backIdx ≤ (c.leaves[c.backLeaf]'backInBounds).length
  sameOrder : c.frontLeaf = c.backLeaf → c.frontIdx ≤ c.backIdx
  diffStrict : c.frontLeaf < c.backLeaf →
    c.frontIdx < (c.leaves[c.frontLeaf]'(by omega)).length ∧ 0 < c.backIdx

/-- Exact remaining sequence of entries between `(frontLeaf, frontIdx)` and `(backLeaf, backIdx)`. -/
def remaining (c : LeafCursor K V) : List (K × V) :=
  if c.frontLeaf = c.backLeaf then
    match c.leaves[c.frontLeaf]? with
    | some lf => (lf.take c.backIdx).drop c.frontIdx
    | none => []
  else
    let frontPart := match c.leaves[c.frontLeaf]? with
      | some lf => lf.drop c.frontIdx
      | none => []
    let midPart := ((c.leaves.drop (c.frontLeaf + 1)).take (c.backLeaf - (c.frontLeaf + 1))).flatten
    let backPart := match c.leaves[c.backLeaf]? with
      | some lf => lf.take c.backIdx
      | none => []
    frontPart ++ midPart ++ backPart

/-- Advance one entry from the front (models `RawCursor::next`). -/
def next (c : LeafCursor K V) : Option (K × V) × LeafCursor K V :=
  if c.frontLeaf = c.backLeaf then
    if c.frontIdx < c.backIdx then
      match c.leaves[c.frontLeaf]? with
      | some lf =>
          (lf[c.frontIdx]?, { c with frontIdx := c.frontIdx + 1 })
      | none => (none, c)
    else
      (none, c)
  else
    match c.leaves[c.frontLeaf]? with
    | some lf =>
        let item := lf[c.frontIdx]?
        if c.frontIdx + 1 < lf.length then
          (item, { c with frontIdx := c.frontIdx + 1 })
        else
          (item, { c with frontLeaf := c.frontLeaf + 1, frontIdx := 0 })
    | none => (none, c)

/-- Advance one entry from the back (models `RawCursor::next_back`). -/
def nextBack (c : LeafCursor K V) : Option (K × V) × LeafCursor K V :=
  if c.frontLeaf = c.backLeaf then
    if c.frontIdx < c.backIdx then
      match c.leaves[c.backLeaf]? with
      | some lf =>
          (lf[c.backIdx - 1]?, { c with backIdx := c.backIdx - 1 })
      | none => (none, c)
    else
      (none, c)
  else
    match c.leaves[c.backLeaf]? with
    | some lf =>
        let item := lf[c.backIdx - 1]?
        if c.backIdx > 1 then
          (item, { c with backIdx := c.backIdx - 1 })
        else
          let prevLen := match c.leaves[c.backLeaf - 1]? with | some plf => plf.length | none => 0
          (item, { c with backLeaf := c.backLeaf - 1, backIdx := prevLen })
    | none => (none, c)

/-- Initialize a full-tree cursor from a non-empty `Node`. -/
def ofNode (n : Node K V) : LeafCursor K V :=
  let lfs := n.leaves
  let lastIdx := lfs.length - 1
  let lastLen := match lfs[lastIdx]? with | some lf => lf.length | none => 0
  { leaves := lfs, frontLeaf := 0, frontIdx := 0, backLeaf := lastIdx, backIdx := lastLen }

theorem ofNode_spec {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V} (hwf : WFNode cfg isRoot h lo hi n) :
    (ofNode n).WF ∧ (ofNode n).remaining = n.toList := by
  unfold ofNode
  let lfs := n.leaves
  have hne_lfs : lfs ≠ [] := hwf.leaves_ne_nil
  have hlen_pos : 0 < lfs.length := by
    cases hl : lfs with | nil => exact absurd hl hne_lfs | cons _ _ => simp
  have hne_all : ∀ lf ∈ lfs, lf ≠ [] := hwf.leaves_nonempty
  have hlast_lt : lfs.length - 1 < lfs.length := by omega
  have hget_last : lfs[lfs.length - 1]? = some lfs[lfs.length - 1] :=
    List.getElem?_eq_getElem hlast_lt
  have h0_ne : lfs[0]'(by omega) ≠ [] := hne_all _ (List.getElem_mem (by omega))
  have hlast_ne : lfs[lfs.length - 1] ≠ [] := hne_all _ (List.getElem_mem hlast_lt)
  have h0_pos : 0 < (lfs[0]'(by omega)).length := by
    cases h0 : lfs[0]'(by omega) with | nil => exact absurd h0 h0_ne | cons _ _ => simp
  have hlast_pos : 0 < lfs[lfs.length - 1].length := by
    cases hl : lfs[lfs.length - 1] with | nil => exact absurd hl hlast_ne | cons _ _ => simp
  dsimp only
  rw [hget_last]
  dsimp only
  refine ⟨⟨hne_all, by dsimp; omega, by dsimp; exact hlast_lt, by dsimp; omega, by dsimp; exact Nat.le_refl _,
    fun _ => by dsimp; omega, fun _ => ⟨by dsimp; exact h0_pos, by dsimp; exact hlast_pos⟩⟩, ?_⟩
  unfold remaining
  dsimp only
  rw [← Node.leaves_flatten]
  by_cases h1 : 0 = lfs.length - 1
  · rw [if_pos h1, List.getElem?_eq_getElem (by omega)]
    dsimp only
    have hl1 : lfs.length = 1 := by omega
    have h0_eq : lfs[lfs.length - 1] = lfs[0]'(by omega) := by congr 1; omega
    rw [h0_eq, List.drop_zero, List.take_length]
    have hsing : lfs = [lfs[0]'(by omega)] := by
      apply List.ext_getElem
      · simp [hl1]
      · intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi2; omega
        subst hi0; rfl
    have hfl := congrArg List.flatten hsing
    simpa [lfs] using hfl.symm
  · rw [if_neg h1, List.getElem?_eq_getElem (by omega), hget_last]
    dsimp only
    rw [List.drop_zero, List.take_length]
    have hsplit : lfs = [lfs[0]'(by omega)] ++
        ((lfs.drop 1).take (lfs.length - 1 - 1)) ++ [lfs[lfs.length - 1]] := by
      have hdrop0 : lfs = lfs[0]'(by omega) :: lfs.drop 1 := by
        simpa using List.drop_eq_getElem_cons (l := lfs) (i := 0) (by omega)
      have hlen_d : (lfs.drop 1).length = lfs.length - 1 := by simp
      have hlast_d : (lfs.drop 1).length - 1 < (lfs.drop 1).length := by omega
      have htd := List.take_append_drop (lfs.length - 1 - 1) (lfs.drop 1)
      have hdr : (lfs.drop 1).drop (lfs.length - 1 - 1) = [lfs[lfs.length - 1]] := by
        apply List.ext_getElem
        · simp; omega
        · intro i _ hi2; simp at hi2; subst hi2
          simp only [List.getElem_drop, List.getElem_cons_zero]
          congr 1; omega
      rw [hdr] at htd
      calc lfs = lfs[0]'(by omega) :: lfs.drop 1 := hdrop0
        _ = lfs[0]'(by omega) :: (List.take (lfs.length - 1 - 1) (lfs.drop 1) ++ [lfs[lfs.length - 1]]) := by
              rw [htd]
        _ = [lfs[0]'(by omega)] ++ List.take (lfs.length - 1 - 1) (lfs.drop 1) ++ [lfs[lfs.length - 1]] := by
              simp [List.append_assoc]
    have hfl := congrArg List.flatten hsplit
    simpa [lfs, List.flatten_append] using hfl.symm

/-- Helper: `l.take (n + 1) = l.take n ++ [l[n]]` for `n < l.length`. -/
private theorem list_take_succ_eq {α : Type} {l : List α} {n : Nat} (hn : n < l.length) :
    l.take (n + 1) = l.take n ++ [l[n]] := by
  rw [List.take_succ, List.getElem?_eq_getElem hn]; rfl

omit [LinOrd K] in
/-- `LeafCursor.next` preserves `WF` and pops the head of `remaining`. -/
theorem next_spec {c : LeafCursor K V} (hwf : c.WF) :
    (c.next).2.WF ∧
    match c.remaining with
    | [] => (c.next).1 = none ∧ (c.next).2.remaining = []
    | x :: xs => (c.next).1 = some x ∧ (c.next).2.remaining = xs := by
  have hf_lt : c.frontLeaf < c.leaves.length := by have := hwf.frontLeBack; have := hwf.backInBounds; omega
  have hget_f : c.leaves[c.frontLeaf]? = some (c.leaves[c.frontLeaf]'hf_lt) :=
    List.getElem?_eq_getElem hf_lt
  have hget_b : c.leaves[c.backLeaf]? = some (c.leaves[c.backLeaf]'hwf.backInBounds) :=
    List.getElem?_eq_getElem hwf.backInBounds
  by_cases hsame : c.frontLeaf = c.backLeaf
  · have hle := hwf.sameOrder hsame
    have hrem_c : c.remaining = ((c.leaves[c.frontLeaf]'hf_lt).take c.backIdx).drop c.frontIdx := by
      unfold remaining; rw [if_pos hsame, hget_f]
    by_cases hlt : c.frontIdx < c.backIdx
    · have hnext_eq : c.next = ((c.leaves[c.frontLeaf]'hf_lt)[c.frontIdx]?,
          { c with frontIdx := c.frontIdx + 1 }) := by
        unfold next; rw [if_pos hsame, if_pos hlt, hget_f]
      have hfi_lf : c.frontIdx < (c.leaves[c.frontLeaf]'hf_lt).length := by
        have := hwf.backIdxLe; simp only [← hsame] at this; omega
      have hdrop_eq : ((c.leaves[c.frontLeaf]'hf_lt).take c.backIdx).drop c.frontIdx =
          (c.leaves[c.frontLeaf]'hf_lt)[c.frontIdx]'hfi_lf ::
          ((c.leaves[c.frontLeaf]'hf_lt).take c.backIdx).drop (c.frontIdx + 1) := by
        have hlt_tk : c.frontIdx < ((c.leaves[c.frontLeaf]'hf_lt).take c.backIdx).length := by
          simp; omega
        rw [List.drop_eq_getElem_cons hlt_tk, List.getElem_take]
      rw [hnext_eq, hrem_c, hdrop_eq]
      refine ⟨⟨hwf.nonemptyLeaves, hwf.frontLeBack, hwf.backInBounds, by dsimp; omega, hwf.backIdxLe,
        fun _ => by dsimp; omega, fun h => by dsimp at h; omega⟩, ?_⟩
      simp only [List.getElem?_eq_getElem hfi_lf, true_and]
      unfold remaining; dsimp only; rw [if_pos hsame, hget_f]
    · have hnext_eq : c.next = (none, c) := by simp [next, hsame, hlt]
      have hnil : ((c.leaves[c.frontLeaf]'hf_lt).take c.backIdx).drop c.frontIdx = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      rw [hnext_eq, hrem_c, hnil]
      exact ⟨hwf, rfl, rfl⟩
  · have hfl_lt_b : c.frontLeaf < c.backLeaf := by have := hwf.frontLeBack; omega
    have ⟨hfi_lt, hbi_pos⟩ := hwf.diffStrict hfl_lt_b
    have hrem_c : c.remaining =
        (c.leaves[c.frontLeaf]'hf_lt).drop c.frontIdx ++
        ((c.leaves.drop (c.frontLeaf + 1)).take (c.backLeaf - (c.frontLeaf + 1))).flatten ++
        (c.leaves[c.backLeaf]'hwf.backInBounds).take c.backIdx := by
      simp [remaining, hsame, hget_f, hget_b]
    have hdrop_f : (c.leaves[c.frontLeaf]'hf_lt).drop c.frontIdx =
        (c.leaves[c.frontLeaf]'hf_lt)[c.frontIdx]'hfi_lt ::
        (c.leaves[c.frontLeaf]'hf_lt).drop (c.frontIdx + 1) :=
      List.drop_eq_getElem_cons hfi_lt
    by_cases hmore : c.frontIdx + 1 < (c.leaves[c.frontLeaf]'hf_lt).length
    · have hnext_eq : c.next = ((c.leaves[c.frontLeaf]'hf_lt)[c.frontIdx]?,
          { c with frontIdx := c.frontIdx + 1 }) := by
        simp [next, hsame, hget_f, hmore]
      rw [hnext_eq, hrem_c, hdrop_f, List.cons_append, List.cons_append]
      refine ⟨⟨hwf.nonemptyLeaves, hwf.frontLeBack, hwf.backInBounds, by dsimp; omega, hwf.backIdxLe,
        fun h => absurd h hsame, fun _ => ⟨by dsimp; exact hmore, hbi_pos⟩⟩, ?_⟩
      simp only [List.getElem?_eq_getElem hfi_lt, true_and]
      simp [remaining, hsame, hget_f, hget_b]
    · have hnext_eq : c.next = ((c.leaves[c.frontLeaf]'hf_lt)[c.frontIdx]?,
          { c with frontLeaf := c.frontLeaf + 1, frontIdx := 0 }) := by
        simp [next, hsame, hget_f, hmore]
      have htail_nil : (c.leaves[c.frontLeaf]'hf_lt).drop (c.frontIdx + 1) = [] :=
        List.drop_eq_nil_of_le (by omega)
      have hf1_lt : c.frontLeaf + 1 < c.leaves.length := by have := hwf.backInBounds; omega
      have hf1_ne : c.leaves[c.frontLeaf + 1]'hf1_lt ≠ [] :=
        hwf.nonemptyLeaves _ (List.getElem_mem hf1_lt)
      have hf1_pos : 0 < (c.leaves[c.frontLeaf + 1]'hf1_lt).length := by
        cases h : c.leaves[c.frontLeaf + 1]'hf1_lt with
        | nil => exact absurd h hf1_ne
        | cons _ _ => simp
      rw [hnext_eq, hrem_c, hdrop_f, htail_nil, List.cons_append, List.cons_append, List.nil_append]
      refine ⟨⟨hwf.nonemptyLeaves, by dsimp; omega, hwf.backInBounds, by dsimp; omega, hwf.backIdxLe,
        fun _ => by dsimp; omega, fun _ => ⟨by dsimp; exact hf1_pos, hbi_pos⟩⟩, ?_⟩
      simp only [List.getElem?_eq_getElem hfi_lt, true_and]
      unfold remaining
      dsimp only
      by_cases hreach : c.frontLeaf + 1 = c.backLeaf
      · rw [if_pos hreach]
        have hget_f1 : c.leaves[c.frontLeaf + 1]? = some (c.leaves[c.backLeaf]'hwf.backInBounds) := by
          simp only [hreach, hget_b]
        rw [hget_f1]
        dsimp only
        rw [List.drop_zero]
        have hmid_nil : (c.leaves.drop (c.frontLeaf + 1)).take (c.backLeaf - (c.frontLeaf + 1)) = [] := by
          rw [show c.backLeaf - (c.frontLeaf + 1) = 0 by omega]; rfl
        rw [hmid_nil, List.flatten_nil, List.nil_append]
      · rw [if_neg hreach]
        have hget_f1 : c.leaves[c.frontLeaf + 1]? = some (c.leaves[c.frontLeaf + 1]'hf1_lt) :=
          List.getElem?_eq_getElem hf1_lt
        rw [hget_f1, hget_b]
        dsimp only
        rw [List.drop_zero]
        have hmid_split : (c.leaves.drop (c.frontLeaf + 1)).take (c.backLeaf - (c.frontLeaf + 1)) =
            (c.leaves[c.frontLeaf + 1]'hf1_lt) ::
            (c.leaves.drop (c.frontLeaf + 2)).take (c.backLeaf - (c.frontLeaf + 2)) := by
          rw [List.drop_eq_getElem_cons hf1_lt]
          have hsub : c.backLeaf - (c.frontLeaf + 1) = (c.backLeaf - (c.frontLeaf + 2)) + 1 := by omega
          rw [hsub, List.take_succ_cons]
        rw [hmid_split, List.flatten_cons, List.append_assoc]

omit [LinOrd K] in
/-- `LeafCursor.nextBack` preserves `WF` and pops the last element of `remaining`. -/
theorem nextBack_spec {c : LeafCursor K V} (hwf : c.WF) :
    (c.nextBack).2.WF ∧
    (c.nextBack).1 = c.remaining.getLast? ∧
    (c.nextBack).2.remaining = c.remaining.dropLast := by
  have hf_lt : c.frontLeaf < c.leaves.length := by have := hwf.frontLeBack; have := hwf.backInBounds; omega
  have hget_f : c.leaves[c.frontLeaf]? = some (c.leaves[c.frontLeaf]'hf_lt) :=
    List.getElem?_eq_getElem hf_lt
  have hget_b : c.leaves[c.backLeaf]? = some (c.leaves[c.backLeaf]'hwf.backInBounds) :=
    List.getElem?_eq_getElem hwf.backInBounds
  by_cases hsame : c.frontLeaf = c.backLeaf
  · have hle := hwf.sameOrder hsame
    have hlf_eq : c.leaves[c.frontLeaf]'hf_lt = c.leaves[c.backLeaf]'hwf.backInBounds := by
      congr 1
    have hrem_c : c.remaining = ((c.leaves[c.backLeaf]'hwf.backInBounds).take c.backIdx).drop c.frontIdx := by
      unfold remaining; rw [if_pos hsame, hget_f, hlf_eq]
    by_cases hlt : c.frontIdx < c.backIdx
    · have hnb_eq : c.nextBack = ((c.leaves[c.backLeaf]'hwf.backInBounds)[c.backIdx - 1]?,
          { c with backIdx := c.backIdx - 1 }) := by
        unfold nextBack; rw [if_pos hsame, if_pos hlt, hget_b]
      have hbi1_lt : c.backIdx - 1 < (c.leaves[c.backLeaf]'hwf.backInBounds).length := by
        have := hwf.backIdxLe; omega
      have htk_split : (c.leaves[c.backLeaf]'hwf.backInBounds).take c.backIdx =
          (c.leaves[c.backLeaf]'hwf.backInBounds).take (c.backIdx - 1) ++
          [(c.leaves[c.backLeaf]'hwf.backInBounds)[c.backIdx - 1]'hbi1_lt] := by
        have h1 := list_take_succ_eq hbi1_lt
        have hsub : c.backIdx - 1 + 1 = c.backIdx := by omega
        rwa [hsub] at h1
      have hslice_split : ((c.leaves[c.backLeaf]'hwf.backInBounds).take c.backIdx).drop c.frontIdx =
          ((c.leaves[c.backLeaf]'hwf.backInBounds).take (c.backIdx - 1)).drop c.frontIdx ++
          [(c.leaves[c.backLeaf]'hwf.backInBounds)[c.backIdx - 1]'hbi1_lt] := by
        rw [htk_split, List.drop_append_of_le_length (by simp; omega)]
      rw [hnb_eq]
      refine ⟨⟨hwf.nonemptyLeaves, hwf.frontLeBack, hwf.backInBounds, hwf.frontIdxLe, by dsimp; omega,
        fun _ => by dsimp; omega, fun h => by dsimp at h; omega⟩, ?_, ?_⟩
      · rw [hrem_c, hslice_split, List.getLast?_concat, List.getElem?_eq_getElem hbi1_lt]
      · rw [hrem_c, hslice_split, List.dropLast_concat]
        unfold remaining; dsimp only; rw [if_pos hsame, hget_f, hlf_eq]
    · have hnb_eq : c.nextBack = (none, c) := by simp [nextBack, hsame, hlt]
      have hnil : ((c.leaves[c.backLeaf]'hwf.backInBounds).take c.backIdx).drop c.frontIdx = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      rw [hnb_eq, hrem_c, hnil]
      exact ⟨hwf, rfl, rfl⟩
  · have hfl_lt_b : c.frontLeaf < c.backLeaf := by have := hwf.frontLeBack; omega
    have ⟨hfi_lt, hbi_pos⟩ := hwf.diffStrict hfl_lt_b
    have hrem_c : c.remaining =
        (c.leaves[c.frontLeaf]'hf_lt).drop c.frontIdx ++
        ((c.leaves.drop (c.frontLeaf + 1)).take (c.backLeaf - (c.frontLeaf + 1))).flatten ++
        (c.leaves[c.backLeaf]'hwf.backInBounds).take c.backIdx := by
      simp [remaining, hsame, hget_f, hget_b]
    have hbi1_lt : c.backIdx - 1 < (c.leaves[c.backLeaf]'hwf.backInBounds).length := by
      have := hwf.backIdxLe; omega
    have htk_split : (c.leaves[c.backLeaf]'hwf.backInBounds).take c.backIdx =
        (c.leaves[c.backLeaf]'hwf.backInBounds).take (c.backIdx - 1) ++
        [(c.leaves[c.backLeaf]'hwf.backInBounds)[c.backIdx - 1]'hbi1_lt] := by
      have h1 := list_take_succ_eq hbi1_lt
      have hsub : c.backIdx - 1 + 1 = c.backIdx := by omega
      rwa [hsub] at h1
    by_cases hgt1 : c.backIdx > 1
    · have hnb_eq : c.nextBack = ((c.leaves[c.backLeaf]'hwf.backInBounds)[c.backIdx - 1]?,
          { c with backIdx := c.backIdx - 1 }) := by
        simp [nextBack, hsame, hget_b, hgt1]
      rw [hnb_eq]
      refine ⟨⟨hwf.nonemptyLeaves, hwf.frontLeBack, hwf.backInBounds, hwf.frontIdxLe, by dsimp; omega,
        fun h => absurd h hsame, fun _ => ⟨hfi_lt, by dsimp; omega⟩⟩, ?_, ?_⟩
      · rw [hrem_c, htk_split, ← List.append_assoc, List.getLast?_concat, List.getElem?_eq_getElem hbi1_lt]
      · rw [hrem_c, htk_split, ← List.append_assoc, List.dropLast_concat]
        simp [remaining, hsame, hget_f, hget_b, List.append_assoc]
    · have hbi1 : c.backIdx = 1 := by omega
      have htk0 : (c.leaves[c.backLeaf]'hwf.backInBounds).take (c.backIdx - 1) = [] := by
        rw [show c.backIdx - 1 = 0 by omega]; rfl
      have hpb_lt : c.backLeaf - 1 < c.leaves.length := by have := hwf.backInBounds; omega
      have hget_pb : c.leaves[c.backLeaf - 1]? = some (c.leaves[c.backLeaf - 1]'hpb_lt) :=
        List.getElem?_eq_getElem hpb_lt
      have hpb_ne : c.leaves[c.backLeaf - 1]'hpb_lt ≠ [] :=
        hwf.nonemptyLeaves _ (List.getElem_mem hpb_lt)
      have hpb_pos : 0 < (c.leaves[c.backLeaf - 1]'hpb_lt).length := by
        cases h : c.leaves[c.backLeaf - 1]'hpb_lt with
        | nil => exact absurd h hpb_ne
        | cons _ _ => simp
      have hnb_eq : c.nextBack = ((c.leaves[c.backLeaf]'hwf.backInBounds)[c.backIdx - 1]?,
          { c with backLeaf := c.backLeaf - 1, backIdx := (c.leaves[c.backLeaf - 1]'hpb_lt).length }) := by
        simp [nextBack, hsame, hget_b, hgt1, hget_pb]
      rw [hnb_eq]
      refine ⟨⟨hwf.nonemptyLeaves, by dsimp; omega, hpb_lt, hwf.frontIdxLe, by dsimp; omega,
        fun heq => by dsimp at heq; have := hfi_lt; simp only [heq] at this; dsimp; omega,
        fun _ => ⟨hfi_lt, by dsimp; exact hpb_pos⟩⟩, ?_, ?_⟩
      · rw [hrem_c, htk_split, htk0, List.nil_append, List.getLast?_concat, List.getElem?_eq_getElem hbi1_lt]
      · rw [hrem_c, htk_split, htk0, List.nil_append, List.dropLast_concat]
        unfold remaining
        dsimp only
        by_cases hreach : c.frontLeaf = c.backLeaf - 1
        · rw [if_pos hreach, hget_f]
          dsimp only
          have hlf_eq : c.leaves[c.frontLeaf]'hf_lt = c.leaves[c.backLeaf - 1]'hpb_lt := by
            congr 1
          rw [← hlf_eq, List.take_length]
          have hmid_nil : (c.leaves.drop (c.frontLeaf + 1)).take (c.backLeaf - (c.frontLeaf + 1)) = [] := by
            rw [show c.backLeaf - (c.frontLeaf + 1) = 0 by omega]; rfl
          rw [hmid_nil, List.flatten_nil, List.append_nil]
        · rw [if_neg hreach, hget_f, hget_pb]
          dsimp only
          rw [List.take_length]
          have hmid_split : (c.leaves.drop (c.frontLeaf + 1)).take (c.backLeaf - (c.frontLeaf + 1)) =
              (c.leaves.drop (c.frontLeaf + 1)).take (c.backLeaf - 1 - (c.frontLeaf + 1)) ++
              [c.leaves[c.backLeaf - 1]'hpb_lt] := by
            have hsub : c.backLeaf - (c.frontLeaf + 1) = (c.backLeaf - 1 - (c.frontLeaf + 1)) + 1 := by omega
            rw [hsub, List.take_succ, List.getElem?_drop]
            have hidx_eq : c.frontLeaf + 1 + (c.backLeaf - 1 - (c.frontLeaf + 1)) = c.backLeaf - 1 := by omega
            rw [hidx_eq, hget_pb]; rfl
          rw [hmid_split, List.flatten_append, List.flatten_singleton, List.append_assoc]

/-- Execute an arbitrary sequence of `next` (`true`) and `nextBack` (`false`) steps on a cursor. -/
def runOps (ops : List Bool) (c : LeafCursor K V) : List (Option (K × V)) :=
  match ops with
  | [] => []
  | true :: rest =>
      let (item, c') := c.next
      item :: runOps rest c'
  | false :: rest =>
      let (item, c') := c.nextBack
      item :: runOps rest c'

/-- Reference front/back pop sequence on a plain list. -/
def listRunOps (ops : List Bool) (l : List (K × V)) : List (Option (K × V)) :=
  match ops with
  | [] => []
  | true :: rest =>
      match l with
      | [] => none :: listRunOps rest []
      | x :: xs => some x :: listRunOps rest xs
  | false :: rest =>
      l.getLast? :: listRunOps rest l.dropLast

omit [LinOrd K] in
/-- Arbitrary interleavings of `next` and `nextBack` on a valid `LeafCursor` produce the
    EXACT same stream as front/back pops on `c.remaining`! -/
theorem runOps_eq_listRunOps (ops : List Bool) {c : LeafCursor K V} (hwf : c.WF) :
    c.runOps ops = listRunOps ops c.remaining := by
  induction ops generalizing c with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | true =>
      simp only [runOps, listRunOps]
      have ⟨hwf', hrem⟩ := next_spec hwf
      cases hr : c.remaining with
      | nil =>
        rw [hr] at hrem
        rw [hrem.1, ih hwf', hrem.2]
      | cons x xs =>
        rw [hr] at hrem
        rw [hrem.1, ih hwf', hrem.2]
    | false =>
      simp only [runOps, listRunOps]
      have ⟨hwf', hitem, hrem⟩ := nextBack_spec hwf
      rw [hitem, ih hwf', hrem]

end LeafCursor

end Range

end BPlusTree
