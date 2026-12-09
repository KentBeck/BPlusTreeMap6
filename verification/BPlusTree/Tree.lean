import BPlusTree.Order

/-!
# B+ Tree Data Model and Fence-Bounded Invariants

Models the exact structural invariants of `BPlusTreeMap6` (`src/invariants.rs` and
`src/node/raw.rs`):
- Parameterized `Config` with even `leafCap ≥ 4`, `branchCap ≥ 4`, `leafMin = leafCap / 2`,
  `branchMin = branchCap / 2`.
- `Node K V` with `leaf` and `branch` constructors.
- Top-down fence-bounded validity predicate `WFNode cfg isRoot h lo hi node`,
  enforcing uniform height, occupancy bounds, strict sortedness, and separator fence bounds
  (`lo ≤ k < hi`).
- `toList` (the leaf-chain sequence) and branch decomposition lemmas around a chosen child.
-/

namespace BPlusTree

/-- Node capacity configuration matching `src/node/raw.rs`. -/
structure Config where
  leafCap : Nat
  branchCap : Nat
  hLeafCap : 4 ≤ leafCap
  hLeafEven : leafCap % 2 = 0
  hBranchCap : 4 ≤ branchCap
  hBranchEven : branchCap % 2 = 0

namespace Config

def leafMin (cfg : Config) : Nat := cfg.leafCap / 2
def branchMin (cfg : Config) : Nat := cfg.branchCap / 2

theorem leafMin_ge_two (cfg : Config) : 2 ≤ cfg.leafMin := by
  unfold leafMin; have := cfg.hLeafCap; omega

theorem branchMin_ge_two (cfg : Config) : 2 ≤ cfg.branchMin := by
  unfold branchMin; have := cfg.hBranchCap; omega

theorem leafMin_ge_one (cfg : Config) : 1 ≤ cfg.leafMin := by
  have := cfg.leafMin_ge_two; omega

theorem branchMin_ge_one (cfg : Config) : 1 ≤ cfg.branchMin := by
  have := cfg.branchMin_ge_two; omega

theorem two_mul_leafMin (cfg : Config) : 2 * cfg.leafMin = cfg.leafCap := by
  unfold leafMin; have := cfg.hLeafEven; omega

theorem two_mul_branchMin (cfg : Config) : 2 * cfg.branchMin = cfg.branchCap := by
  unfold branchMin; have := cfg.hBranchEven; omega

theorem leafMin_le_leafCap (cfg : Config) : cfg.leafMin ≤ cfg.leafCap := by
  have := cfg.two_mul_leafMin; omega

theorem branchMin_le_branchCap (cfg : Config) : cfg.branchMin ≤ cfg.branchCap := by
  have := cfg.two_mul_branchMin; omega

/-- `--features small-nodes` configuration (`4 / 4`). -/
def smallNodes : Config where
  leafCap := 4
  branchCap := 4
  hLeafCap := by omega
  hLeafEven := by omega
  hBranchCap := by omega
  hBranchEven := by omega

/-- Adaptive production configuration for `(u64, u64)` (`32 / 256`). -/
def u64Default : Config where
  leafCap := 32
  branchCap := 256
  hLeafCap := by omega
  hLeafEven := by omega
  hBranchCap := by omega
  hBranchEven := by omega

end Config

/-- Pure B+ tree node (matching `LeafNode` and `BranchNode`). -/
inductive Node (K V : Type) where
  | leaf (entries : List (K × V))
  | branch (keys : List K) (children : List (Node K V))

/-- Top-level B+ tree container (matching `TreeStorage<K, V>`). -/
structure Tree (K V : Type) where
  root : Option (Node K V)

namespace Node

/-- Left-to-right concatenation of all leaf entries (denotational leaf-chain semantics). -/
def toList {K V : Type} : Node K V → List (K × V)
  | .leaf entries => entries
  | .branch _ children => children.flatMap toList

/-- Tree height (`0` for a `LeafNode`, `1 + height child0` for a `BranchNode`). -/
def height {K V : Type} : Node K V → Nat
  | .leaf _ => 0
  | .branch _ [] => 0
  | .branch _ (c :: _) => c.height + 1

/-- Leftmost entry in a non-empty subtree. -/
def leftmostEntry {K V : Type} : Node K V → Option (K × V)
  | .leaf entries => entries.head?
  | .branch _ [] => none
  | .branch _ (c :: _) => c.leftmostEntry

set_option linter.unusedVariables false in
/-- Rightmost entry in a non-empty subtree. -/
def rightmostEntry {K V : Type} : Node K V → Option (K × V)
  | .leaf entries => entries.getLast?
  | .branch _ children =>
      match h : children.getLast? with
      | none => none
      | some c => c.rightmostEntry
termination_by n => sizeOf n
decreasing_by
  have hmem : c ∈ children := List.mem_of_getLast? h
  have hsz : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hmem
  simp [Node.branch.sizeOf_spec]
  omega

end Node

namespace Tree

def empty {K V : Type} : Tree K V := ⟨none⟩

def toList {K V : Type} (t : Tree K V) : List (K × V) :=
  match t.root with
  | none => []
  | some r => r.toList

def size {K V : Type} (t : Tree K V) : Nat := t.toList.length

end Tree

section ChildBounds

variable {K : Type}

/-- Lower fence bound for child `i` of a `BranchNode` with parent lower bound `lo`
    and separator list `keys`. Matches `src/invariants.rs`: `i == 0 ? lo : some keys[i - 1]`. -/
def childLo (lo : Option K) (keys : List K) (i : Nat) : Option K :=
  if i = 0 then lo else keys[i - 1]?

/-- Upper fence bound for child `i` of a `BranchNode` with parent upper bound `hi`
    and separator list `keys`. Matches `src/invariants.rs`: `i == keys.length ? hi : some keys[i]`. -/
def childHi (hi : Option K) (keys : List K) (i : Nat) : Option K :=
  match keys[i]? with
  | some k => some k
  | none => hi

theorem childLo_zero (lo : Option K) (keys : List K) :
    childLo lo keys 0 = lo := rfl

theorem childLo_succ (lo : Option K) (keys : List K) (i : Nat) :
    childLo lo keys (i + 1) = keys[i]? := rfl

theorem childLo_succ_lt (lo : Option K) {keys : List K} {i : Nat} (hi_k : i < keys.length) :
    childLo lo keys (i + 1) = some keys[i] := by
  simp [childLo, hi_k]

theorem childHi_lt (hi : Option K) {keys : List K} {i : Nat} (hi_k : i < keys.length) :
    childHi hi keys i = some keys[i] := by
  simp [childHi, hi_k]

theorem childHi_end (hi : Option K) (keys : List K) :
    childHi hi keys keys.length = hi := by
  simp [childHi]

theorem childLo_cons_succ (lo : Option K) (k : K) (ks : List K) (i : Nat) :
    childLo lo (k :: ks) (i + 1) = childLo (some k) ks i := by
  cases i <;> simp [childLo]

theorem childHi_cons_succ (hi : Option K) (k : K) (ks : List K) (i : Nat) :
    childHi hi (k :: ks) (i + 1) = childHi hi ks i := by
  simp [childHi]

end ChildBounds

section Invariants

variable {K V : Type} [LinOrd K]

theorem childLo_weaken {lo lo' : Option K} (hlo : LoLe lo' lo) (keys : List K) (i : Nat) :
    LoLe (childLo lo' keys i) (childLo lo keys i) := by
  cases i with
  | zero => exact hlo
  | succ _ => exact loLe_refl _

theorem childHi_weaken {hi hi' : Option K} (hhi : HiLe hi hi') (keys : List K) (i : Nat) :
    HiLe (childHi hi keys i) (childHi hi' keys i) := by
  unfold childHi
  cases keys[i]? with
  | some k => exact hiLe_refl _
  | none => exact hhi

/-- Fence-bounded B+ tree validity predicate matching `check_node` in `src/invariants.rs`. -/
inductive WFNode (cfg : Config) : Bool → Nat → Option K → Option K → Node K V → Prop where
  | leaf {isRoot : Bool} {lo hi : Option K} {entries : List (K × V)} :
      (if isRoot then 1 else cfg.leafMin) ≤ entries.length →
      entries.length ≤ cfg.leafCap →
      BoundedSorted lo hi (entries.map Prod.fst) →
      WFNode cfg isRoot 0 lo hi (.leaf entries)
  | branch {isRoot : Bool} {h : Nat} {lo hi : Option K}
      {keys : List K} {children : List (Node K V)} :
      keys.length + 1 = children.length →
      (if isRoot then 1 else cfg.branchMin) ≤ keys.length →
      keys.length ≤ cfg.branchCap →
      BoundedSorted lo hi keys →
      (∀ i (hi_c : i < children.length),
        WFNode cfg false h (childLo lo keys i) (childHi hi keys i) children[i]) →
      WFNode cfg isRoot (h + 1) lo hi (.branch keys children)

/-- Top-level tree validity matching `BPlusTreeMap::check_invariants`. -/
def Tree.WF (cfg : Config) (t : Tree K V) : Prop :=
  match t.root with
  | none => True
  | some r => ∃ h, WFNode cfg true h none none r

theorem Tree.wf_empty (cfg : Config) : (Tree.empty (K := K) (V := V)).WF cfg := trivial

/-- Widening fence bounds preserves `WFNode`. -/
theorem WFNode.weaken {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo lo' hi hi' : Option K} {n : Node K V}
    (hlo : LoLe lo' lo) (hhi : HiLe hi hi')
    (hwf : WFNode cfg isRoot h lo hi n) :
    WFNode cfg isRoot h lo' hi' n := by
  induction hwf generalizing lo' hi' with
  | leaf hmin hmax hsort =>
    exact WFNode.leaf hmin hmax (boundedSorted_weaken hlo hhi hsort)
  | branch hlen hmin hmax hsort hch ih =>
    refine WFNode.branch hlen hmin hmax (boundedSorted_weaken hlo hhi hsort) ?_
    intro i hi_c
    exact ih i hi_c (childLo_weaken hlo _ i) (childHi_weaken hhi _ i)

/-- Any valid non-root node is also a valid root node (since `1 ≤ min`). -/
theorem WFNode.toRoot {cfg : Config} {h : Nat} {lo hi : Option K} {n : Node K V}
    (hwf : WFNode cfg false h lo hi n) : WFNode cfg true h lo hi n := by
  cases hwf with
  | leaf hmin hmax hsort =>
    have h1 := cfg.leafMin_ge_one
    exact WFNode.leaf (by simp at hmin ⊢; omega) hmax hsort
  | branch hlen hmin hmax hsort hch =>
    have h1 := cfg.branchMin_ge_one
    exact WFNode.branch hlen (by simp at hmin ⊢; omega) hmax hsort hch

/-- Height of a valid node equals its height index `h`. -/
theorem WFNode.height_eq {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V}
    (hwf : WFNode cfg isRoot h lo hi n) : n.height = h := by
  induction hwf with
  | leaf _ _ _ => rfl
  | @branch _ h' _ _ keys children hlen _ _ _ _ ih =>
    cases children with
    | nil => simp at hlen
    | cons c cs =>
      simp only [Node.height]
      have h0 := ih 0 (by simp)
      simp at h0
      omega

/-- Helper: concatenating `toList` across fence-bounded children produces a `BoundedSorted` list. -/
theorem flatMap_boundedSorted {lo hi : Option K} :
    ∀ (keys : List K) (children : List (Node K V)),
      keys.length + 1 = children.length →
      BoundedSorted lo hi keys →
      (∀ i (hi_c : i < children.length),
        BoundedSorted (childLo lo keys i) (childHi hi keys i)
          (children[i].toList.map Prod.fst)) →
      BoundedSorted lo hi ((children.flatMap Node.toList).map Prod.fst)
  | [], [c], _, _, hch => by
    have h0 := hch 0 (by simp)
    simpa [childLo, childHi] using h0
  | [], [], hlen, _, _ => by simp at hlen
  | [], _ :: _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | k :: ks, c :: cs, hlen, hks, hch => by
    have hlen' : ks.length + 1 = cs.length := by simp at hlen; omega
    have hk_bound : InBounds lo hi k := hks.2 k (by simp)
    have hks' : BoundedSorted (some k) hi ks := by
      refine ⟨hks.1.2, ?_⟩
      intro x hx
      exact ⟨le_of_lt (hks.1.1 x hx), (hks.2 x (List.mem_cons_of_mem _ hx)).2⟩
    have hc : BoundedSorted lo (some k) (c.toList.map Prod.fst) := by
      have h0 := hch 0 (by simp)
      simpa [childLo, childHi] using h0
    have hcs : BoundedSorted (some k) hi ((cs.flatMap Node.toList).map Prod.fst) := by
      apply flatMap_boundedSorted ks cs hlen' hks'
      intro i hi_cs
      have h_i := hch (i + 1) (by simp; omega)
      simpa [childLo_cons_succ, childHi_cons_succ] using h_i
    simpa [List.flatMap_cons, List.map_append] using
      boundedSorted_append hc hcs hk_bound.1 hk_bound.2

/-- Every valid node's flattened leaf chain is strictly sorted and within `[lo, hi)`. -/
theorem WFNode.toList_boundedSorted {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V}
    (hwf : WFNode cfg isRoot h lo hi n) :
    BoundedSorted lo hi (n.toList.map Prod.fst) := by
  induction hwf with
  | leaf _ _ hsort => simpa [Node.toList] using hsort
  | branch hlen _ _ hsort _ ih =>
    simpa [Node.toList] using flatMap_boundedSorted _ _ hlen hsort ih

theorem Tree.toList_strictSorted {cfg : Config} {t : Tree K V} (hwf : t.WF cfg) :
    StrictSorted (t.toList.map Prod.fst) := by
  unfold Tree.WF at hwf
  unfold Tree.toList
  cases hroot : t.root with
  | none => exact strictSorted_nil
  | some r =>
    rw [hroot] at hwf
    rcases hwf with ⟨h, hr⟩
    exact hr.toList_boundedSorted.1

/-- Every valid node has at least one entry in its leaf chain. -/
theorem WFNode.toList_nonempty {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V}
    (hwf : WFNode cfg isRoot h lo hi n) : n.toList ≠ [] := by
  induction hwf with
  | @leaf isRoot' _ _ entries hmin _ _ =>
    have hpos : 0 < entries.length := by
      cases isRoot' <;> simp at hmin
      · have := cfg.leafMin_ge_one; omega
      · omega
    intro hemp
    simp [Node.toList] at hemp
    rw [hemp] at hpos
    simp at hpos
  | @branch _ _ _ _ keys children hlen _ _ _ _ ih =>
    cases children with
    | nil => simp at hlen
    | cons c cs =>
      have hc := ih 0 (by simp)
      simp only [Node.toList, List.flatMap_cons]
      intro hemp
      have := List.append_eq_nil_iff.mp hemp
      exact hc this.1

/-- `leftmostEntry` equals `toList.head?` for every valid node. -/
theorem WFNode.leftmostEntry_eq_head? {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V}
    (hwf : WFNode cfg isRoot h lo hi n) : n.leftmostEntry = n.toList.head? := by
  induction hwf with
  | leaf _ _ _ => simp [Node.leftmostEntry, Node.toList]
  | @branch _ _ _ _ keys children hlen _ _ _ hch ih =>
    cases children with
    | nil => simp at hlen
    | cons c cs =>
      simp only [Node.leftmostEntry, Node.toList, List.flatMap_cons]
      have hne : c.toList ≠ [] := (hch 0 (by simp)).toList_nonempty
      have hhead : (c.toList ++ cs.flatMap Node.toList).head? = c.toList.head? := by
        cases hc : c.toList with
        | nil => exact absurd hc hne
        | cons x xs => rfl
      rw [hhead]
      exact ih 0 (by simp)

/-- `rightmostEntry` equals `toList.getLast?` for every valid node. -/
theorem WFNode.rightmostEntry_eq_getLast? {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V}
    (hwf : WFNode cfg isRoot h lo hi n) : n.rightmostEntry = n.toList.getLast? := by
  induction hwf with
  | leaf _ _ _ => simp [Node.rightmostEntry, Node.toList]
  | @branch _ _ _ _ keys children hlen _ _ _ hch ih =>
    have hne_c : children ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
    have hlast_idx : children.length - 1 < children.length := by
      cases children with
      | nil => exact absurd rfl hne_c
      | cons _ _ => simp
    have hgetLast : children.getLast? = some children[children.length - 1] := by
      rw [List.getLast?_eq_getElem?]
      simp [hlast_idx]
    have hsplit : children = children.take (children.length - 1) ++ [children[children.length - 1]] := by
      have h1 := List.take_append_drop (children.length - 1) children
      have hdrop : children.drop (children.length - 1) = [children[children.length - 1]] := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          simp at hi2
          subst hi2
          simp [List.getElem_drop]
      rw [hdrop] at h1
      exact h1.symm
    have hne_last : children[children.length - 1].toList ≠ [] :=
      (hch (children.length - 1) hlast_idx).toList_nonempty
    rw [Node.rightmostEntry]
    split
    · rename_i hnone
      rw [hgetLast] at hnone
      simp at hnone
    · rename_i c hsome
      rw [hgetLast] at hsome
      injection hsome with hc_eq
      subst hc_eq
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

/-! ## Branch Child-Slice Decomposition Lemmas -/

/-- Every key in `children[j]` for `j < i` is strictly less than `keys[i - 1]`. -/
theorem branch_left_children_lt {cfg : Config} {h : Nat} {lo hi : Option K}
    {keys : List K} {children : List (Node K V)}
    (hlen : keys.length + 1 = children.length)
    (hsort : BoundedSorted lo hi keys)
    (hch : ∀ j (hj : j < children.length),
      WFNode cfg false h (childLo lo keys j) (childHi hi keys j) children[j])
    {i : Nat} (hi_pos : 0 < i) (hi_le : i ≤ keys.length) :
    ∀ p ∈ (children.take i).flatMap Node.toList, p.1 < keys[i - 1]'(by omega) := by
  intro p hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨c, hc_mem, hp_c⟩
  rcases List.getElem_of_mem hc_mem with ⟨j, hj_len, rfl⟩
  have hj_lt_i : j < i := by simp at hj_len; omega
  have hj_c : j < children.length := by omega
  have hj_k : j < keys.length := by omega
  rw [List.getElem_take] at hp_c
  have hwf_j := hch j hj_c
  have hbs_j := hwf_j.toList_boundedSorted
  have hp_hi : HiBound (childHi hi keys j) p.1 :=
    (hbs_j.2 p.1 (List.mem_map_of_mem hp_c)).2
  rw [childHi_lt hi hj_k] at hp_hi
  have hle : keys[j] ≤ keys[i - 1]'(by omega) :=
    strictSorted_getElem_le hsort.1 hj_k (by omega) (by omega)
  exact lt_of_lt_of_le hp_hi hle

/-- Every key in `children[j]` for `j > i` is `≥ keys[i]`. -/
theorem branch_right_children_ge {cfg : Config} {h : Nat} {lo hi : Option K}
    {keys : List K} {children : List (Node K V)}
    (hlen : keys.length + 1 = children.length)
    (hsort : BoundedSorted lo hi keys)
    (hch : ∀ j (hj : j < children.length),
      WFNode cfg false h (childLo lo keys j) (childHi hi keys j) children[j])
    {i : Nat} (hi_k : i < keys.length) :
    ∀ p ∈ (children.drop (i + 1)).flatMap Node.toList, keys[i] ≤ p.1 := by
  intro p hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨c, hc_mem, hp_c⟩
  rcases List.getElem_of_mem hc_mem with ⟨j, hj_len, rfl⟩
  have hij_c : i + 1 + j < children.length := by simp at hj_len; omega
  rw [List.getElem_drop] at hp_c
  have hwf_j := hch (i + 1 + j) hij_c
  have hbs_j := hwf_j.toList_boundedSorted
  have hp_lo : LoBound (childLo lo keys (i + 1 + j)) p.1 :=
    (hbs_j.2 p.1 (List.mem_map_of_mem hp_c)).1
  have hidx_k : i + j < keys.length := by omega
  have hlo_eq : childLo lo keys (i + 1 + j) = some keys[i + j] := by
    have : i + 1 + j = (i + j) + 1 := by omega
    rw [this, childLo_succ_lt lo hidx_k]
  rw [hlo_eq] at hp_lo
  have hle : keys[i] ≤ keys[i + j] :=
    strictSorted_getElem_le hsort.1 hi_k hidx_k (by omega)
  exact le_trans hle hp_lo

omit [LinOrd K] in
/-- Decomposes `children.flatMap Node.toList` around index `i`. -/
theorem flatMap_split_at {children : List (Node K V)} {i : Nat} (hi : i < children.length) :
    children.flatMap Node.toList =
      (children.take i).flatMap Node.toList ++
      children[i].toList ++
      (children.drop (i + 1)).flatMap Node.toList := by
  have h1 : children = children.take i ++ children[i] :: children.drop (i + 1) := by
    have htd := List.take_append_drop i children
    have hdrop : children.drop i = children[i] :: children.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    rw [hdrop] at htd
    exact htd.symm
  have h2 := congrArg (List.flatMap Node.toList) h1
  rw [List.flatMap_append, List.flatMap_cons, ← List.append_assoc] at h2
  exact h2

/-- If `k` lies in `[childLo lo keys i, childHi hi keys i)`, then every entry in
    `children.take i` has key `< k` and every entry in `children.drop (i + 1)` has key `> k`. -/
theorem branch_entries_around_child {cfg : Config} {h : Nat} {lo hi : Option K}
    {keys : List K} {children : List (Node K V)}
    (hlen : keys.length + 1 = children.length)
    (hsort : BoundedSorted lo hi keys)
    (hch : ∀ j (hj : j < children.length),
      WFNode cfg false h (childLo lo keys j) (childHi hi keys j) children[j])
    {i : Nat} (hi_c : i < children.length)
    {k : K} (hk : InBounds (childLo lo keys i) (childHi hi keys i) k) :
    (∀ p ∈ (children.take i).flatMap Node.toList, p.1 < k) ∧
    (∀ p ∈ (children.drop (i + 1)).flatMap Node.toList, k < p.1) := by
  constructor
  · intro p hp
    cases i with
    | zero => simp at hp
    | succ i' =>
      have hi'_k : i' < keys.length := by omega
      have hlt : p.1 < keys[i'] :=
        branch_left_children_lt hlen hsort hch (by omega) (by omega) p hp
      have hk_lo : LoBound (childLo lo keys (i' + 1)) k := hk.1
      rw [childLo_succ_lt lo hi'_k] at hk_lo
      exact lt_of_lt_of_le hlt hk_lo
  · intro p hp
    by_cases hi_k : i < keys.length
    · have hge : keys[i] ≤ p.1 :=
        branch_right_children_ge hlen hsort hch hi_k p hp
      have hk_hi : HiBound (childHi hi keys i) k := hk.2
      rw [childHi_lt hi hi_k] at hk_hi
      exact lt_of_lt_of_le hk_hi hge
    · have hdrop : children.drop (i + 1) = [] := by
        apply List.drop_eq_nil_of_le; omega
      rw [hdrop] at hp
      simp at hp

end Invariants

end BPlusTree
