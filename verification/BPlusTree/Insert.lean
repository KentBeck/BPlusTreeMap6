import BPlusTree.Search

/-!
# Insertion and Upward Leaf / Branch Splitting Verification

Models `src/insert.rs`, `LeafNode::split_and_insert`, and `BranchNode::split_and_insert`:
- `leafInsertAt`: exact `searchLeafIdx`-based replace/insert, proved equal to `alistInsert`.
- `leafInsert`: splits full leaves at `splitAt = cfg.leafMin` (`left` gets `leafMin`,
  `right` gets `leafMin + 1`, promoted separator = `right[0].1`).
- `branchInsertSplit`: inserts `(left_c, sep_c, right_c)` replacing `children[idx]` and
  splits full branches at `mid = cfg.branchMin` (`left` gets `branchMin` keys, middle key
  promoted, `right` gets `branchMin` keys). Reused by `Bulk.lean`.
- `Tree.insert` / `Tree.insertWithOld`: proved to preserve `Tree.WF`, match
  `alistInsert t.toList k v`, return the previous value `t.get k`, and satisfy
  `get_insert_self` / `get_insert_ne`.
-/

namespace BPlusTree

section Insert

variable {K V : Type} [LinOrd K]

/-- Result of inserting into a node: either updated in place or split into two equal-height
    nodes separated by a promoted key. -/
inductive InsertRes (K V : Type) where
  | same (node : Node K V)
  | split (left : Node K V) (sep : K) (right : Node K V)

def InsertRes.toList : InsertRes K V → List (K × V)
  | .same n => n.toList
  | .split l _ r => l.toList ++ r.toList

def InsertRes.WF (cfg : Config) (isRoot : Bool) (h : Nat) (lo hi : Option K) :
    InsertRes K V → Prop
  | .same n => WFNode cfg isRoot h lo hi n
  | .split l sep r =>
      InBounds lo hi sep ∧
      WFNode cfg false h lo (some sep) l ∧
      WFNode cfg false h (some sep) hi r

/-- Any valid node bounded by `[some l, some sep)` witnesses `l < sep` strictly,
    because the node contains at least one entry `p` with `l ≤ p.1 < sep`. -/
theorem strictLo_of_wfNode_hi {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo : Option K} {sep : K} {n : Node K V}
    (hwf : WFNode cfg isRoot h lo (some sep) n) :
    ∀ l, lo = some l → l < sep := by
  intro l hlo
  subst hlo
  have hne := hwf.toList_nonempty
  cases hlist : n.toList with
  | nil => exact absurd hlist hne
  | cons p ps =>
    have hbs := hwf.toList_boundedSorted
    have hp : p.1 ∈ n.toList.map Prod.fst := by rw [hlist]; simp
    have hb := hbs.2 p.1 hp
    exact lt_of_le_of_lt hb.1 hb.2

/-! ## Leaf Slot Insertion (`searchLeafIdx` equivalence to `alistInsert`) -/

/-- Models `search_leaf_keys` followed by `replace_val` or `insert_at`. -/
def leafInsertAt (entries : List (K × V)) (k : K) (v : V) : List (K × V) :=
  let idx := searchLeafIdx entries k
  match entries[idx]? with
  | some (k', _) =>
      if k = k' then entries.set idx (k', v)
      else entries.take idx ++ (k, v) :: entries.drop idx
  | none => entries.take idx ++ (k, v) :: entries.drop idx

theorem leafInsertAt_eq_alistInsert {entries : List (K × V)} {k : K} {v : V}
    (hsort : StrictSorted (entries.map Prod.fst)) :
    leafInsertAt entries k v = alistInsert entries k v := by
  induction entries with
  | nil => rfl
  | cons p ps ih =>
    unfold leafInsertAt
    simp only [searchLeafIdx]
    by_cases hlt : p.1 < k
    · rw [if_pos hlt]
      have h1 : ¬ (k < p.1) := lt_asymm hlt
      have h2 : ¬ (k = p.1) := ne_of_gt hlt
      simp only [alistInsert, h1, h2, ↓reduceIte]
      have hidx : (p :: ps)[1 + searchLeafIdx ps k]? = ps[searchLeafIdx ps k]? := by
        rw [Nat.add_comm]; rfl
      rw [hidx]
      have hrec := ih hsort.2
      unfold leafInsertAt at hrec
      dsimp only at hrec
      cases hget : ps[searchLeafIdx ps k]? with
      | none =>
        rw [hget] at hrec
        dsimp only at hrec ⊢
        have htd : (p :: ps).take (1 + searchLeafIdx ps k) ++
            (k, v) :: (p :: ps).drop (1 + searchLeafIdx ps k) =
            p :: (ps.take (searchLeafIdx ps k) ++ (k, v) :: ps.drop (searchLeafIdx ps k)) := by
          rw [Nat.add_comm]; rfl
        rw [htd, hrec]
      | some q =>
        rw [hget] at hrec
        dsimp only at hrec ⊢
        by_cases heq : k = q.1
        · rw [if_pos heq] at hrec
          rw [if_pos heq]
          have hset : (p :: ps).set (1 + searchLeafIdx ps k) (q.1, v) =
              p :: ps.set (searchLeafIdx ps k) (q.1, v) := by
            rw [Nat.add_comm]; rfl
          rw [hset, hrec]
        · rw [if_neg heq] at hrec
          rw [if_neg heq]
          have htd : (p :: ps).take (1 + searchLeafIdx ps k) ++
              (k, v) :: (p :: ps).drop (1 + searchLeafIdx ps k) =
              p :: (ps.take (searchLeafIdx ps k) ++ (k, v) :: ps.drop (searchLeafIdx ps k)) := by
            rw [Nat.add_comm]; rfl
          rw [htd, hrec]
    · rw [if_neg hlt]
      simp only [List.getElem?_cons_zero, alistInsert]
      by_cases heq : k = p.1
      · have hnotlt : ¬ (k < p.1) := by subst heq; exact LinOrd.lt_irrefl _
        rw [if_pos heq, if_neg hnotlt, if_pos heq]
        rfl
      · have hlt' : k < p.1 := lt_of_le_of_ne (le_of_not_lt hlt) heq
        rw [if_neg heq, if_pos hlt']
        rfl

theorem alistInsert_length_le (entries : List (K × V)) (k : K) (v : V) :
    entries.length ≤ (alistInsert entries k v).length ∧
    (alistInsert entries k v).length ≤ entries.length + 1 := by
  induction entries with
  | nil => simp [alistInsert]
  | cons p ps ih =>
    simp only [alistInsert]
    split
    · simp
    · split
      · simp
      · simp; omega

/-! ## Leaf Insert & Split (`LeafNode::split_and_insert`) -/

def leafInsert (cfg : Config) (entries : List (K × V)) (k : K) (v : V) : InsertRes K V :=
  let entries' := leafInsertAt entries k v
  if entries'.length ≤ cfg.leafCap then
    .same (.leaf entries')
  else
    let splitAt := cfg.leafMin
    let left := entries'.take splitAt
    let right := entries'.drop splitAt
    match right with
    | (sep, _) :: _ => .split (.leaf left) sep (.leaf right)
    | [] => .same (.leaf entries')

theorem leafInsert_spec {cfg : Config} {isRoot : Bool} {lo hi : Option K}
    {entries : List (K × V)} {k : K} {v : V}
    (hmin : (if isRoot then 1 else cfg.leafMin) ≤ entries.length)
    (hmax : entries.length ≤ cfg.leafCap)
    (hsort : BoundedSorted lo hi (entries.map Prod.fst))
    (hk : InBounds lo hi k) :
    (leafInsert cfg entries k v).WF cfg isRoot 0 lo hi ∧
    (leafInsert cfg entries k v).toList = alistInsert entries k v := by
  unfold leafInsert
  rw [leafInsertAt_eq_alistInsert hsort.1]
  have hlen := alistInsert_length_le entries k v
  have hsort' := alistInsert_boundedSorted (v := v) hsort hk
  by_cases hfit : (alistInsert entries k v).length ≤ cfg.leafCap
  · rw [if_pos hfit]
    refine ⟨WFNode.leaf (by omega) hfit hsort', by simp [InsertRes.toList, Node.toList]⟩
  · rw [if_neg hfit]
    have htwo := cfg.two_mul_leafMin
    have hge2 := cfg.leafMin_ge_two
    have hexact : (alistInsert entries k v).length = cfg.leafCap + 1 := by omega
    have hsplit_lt : cfg.leafMin < (alistInsert entries k v).length := by omega
    have hdrop_ne : (alistInsert entries k v).drop cfg.leafMin ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp at this
      omega
    have hdrop_eq : (alistInsert entries k v).drop cfg.leafMin =
        (alistInsert entries k v)[cfg.leafMin]'hsplit_lt ::
        (alistInsert entries k v).drop (cfg.leafMin + 1) :=
      List.drop_eq_getElem_cons hsplit_lt
    dsimp only
    cases hright : (alistInsert entries k v).drop cfg.leafMin with
    | nil => exact absurd hright hdrop_ne
    | cons head tail =>
      have hhead : head = (alistInsert entries k v)[cfg.leafMin]'hsplit_lt := by
        rw [hdrop_eq] at hright
        exact (List.cons.inj hright).1.symm
      have hsep_eq : head.1 = ((alistInsert entries k v).map Prod.fst)[cfg.leafMin]'(by simp; omega) := by
        rw [List.getElem_map, hhead]
      have hsep_bound : InBounds lo hi head.1 := by
        rw [hsep_eq]
        exact hsort'.2 _ (List.getElem_mem _)
      have hl_len : ((alistInsert entries k v).take cfg.leafMin).length = cfg.leafMin := by
        simp; omega
      have hr_len : (head :: tail).length = cfg.leafMin + 1 := by
        rw [← hright]; simp; omega
      have hl_sort : BoundedSorted lo (some head.1)
          (((alistInsert entries k v).take cfg.leafMin).map Prod.fst) := by
        rw [List.map_take, hsep_eq]
        exact boundedSorted_take_lt hsort' (by simp; omega)
      have hr_sort : BoundedSorted (some head.1) hi ((head :: tail).map Prod.fst) := by
        rw [← hright, List.map_drop, hsep_eq]
        exact boundedSorted_drop_ge hsort' (by simp; omega)
      refine ⟨⟨hsep_bound,
        WFNode.leaf (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by omega) hl_sort,
        WFNode.leaf (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by omega) hr_sort⟩, ?_⟩
      simp only [InsertRes.toList, Node.toList]
      rw [← hright, List.take_append_drop]

/-! ## Branch Child Replacement & Splitting (`BranchNode::insert_at` / `split_and_insert`) -/

/-- Inserting `sep` at `idx` into `keys` preserves `BoundedSorted lo hi` whenever
    `sep` is strictly above `childLo lo keys idx` (witnessed by a non-empty `left_c`)
    and strictly below `childHi hi keys idx`. -/
theorem boundedSorted_insert_at {lo hi : Option K} {keys : List K} {idx : Nat} {sep : K}
    (hsort : BoundedSorted lo hi keys)
    (hidx : idx ≤ keys.length)
    (hsep : InBounds (childLo lo keys idx) (childHi hi keys idx) sep)
    (hstrict : ∀ l, childLo lo keys idx = some l → l < sep) :
    BoundedSorted lo hi (keys.take idx ++ sep :: keys.drop idx) := by
  have hsep_in : InBounds lo hi sep := by
    constructor
    · cases idx with
      | zero => exact hsep.1
      | succ i' =>
        have hi'_k : i' < keys.length := by omega
        have hlo_s : LoBound (childLo lo keys (i' + 1)) sep := hsep.1
        rw [childLo_succ_lt lo hi'_k] at hlo_s
        exact loLe_of_loBound (hsort.2 keys[i'] (List.getElem_mem hi'_k)).1 sep hlo_s
    · by_cases hlt : idx < keys.length
      · have hhi_s : HiBound (childHi hi keys idx) sep := hsep.2
        rw [childHi_lt hi hlt] at hhi_s
        exact hiLe_of_hiBound (hsort.2 keys[idx] (List.getElem_mem hlt)).2 sep hhi_s
      · have heq : idx = keys.length := by omega
        rw [heq, childHi_end] at hsep
        exact hsep.2
  have htake : BoundedSorted lo (some sep) (keys.take idx) := by
    refine ⟨strictSorted_take idx hsort.1, ?_⟩
    intro x hx
    rcases List.getElem_of_mem hx with ⟨j, hj_len, rfl⟩
    have hj_lt : j < idx := by simp at hj_len; omega
    have hj_k : j < keys.length := by omega
    rw [List.getElem_take]
    refine ⟨(hsort.2 keys[j] (List.getElem_mem hj_k)).1, ?_⟩
    cases idx with
    | zero => omega
    | succ i' =>
      have hi'_k : i' < keys.length := by omega
      have hlt_sep : keys[i'] < sep := hstrict keys[i'] (childLo_succ_lt lo hi'_k)
      have hle : keys[j] ≤ keys[i'] := strictSorted_getElem_le hsort.1 hj_k hi'_k (by omega)
      exact lt_of_le_of_lt hle hlt_sep
  have hdrop_gt : ∀ y ∈ keys.drop idx, sep < y := by
    intro y hy
    rcases List.getElem_of_mem hy with ⟨j, hj_len, rfl⟩
    have hij : idx + j < keys.length := by simp at hj_len; omega
    have hidx_lt : idx < keys.length := by omega
    rw [List.getElem_drop]
    have hhi_s : HiBound (childHi hi keys idx) sep := hsep.2
    rw [childHi_lt hi hidx_lt] at hhi_s
    have hle : keys[idx] ≤ keys[idx + j] := strictSorted_getElem_le hsort.1 hidx_lt hij (by omega)
    exact lt_of_lt_of_le hhi_s hle
  have hdrop : BoundedSorted (some sep) hi (keys.drop idx) := by
    refine ⟨strictSorted_drop idx hsort.1, ?_⟩
    intro y hy
    exact ⟨le_of_lt (hdrop_gt y hy), (hsort.2 y (List.mem_of_mem_drop hy)).2⟩
  exact boundedSorted_append_sep htake hsep_in hdrop hdrop_gt

omit [LinOrd K] in
/-- Helper: `childLo` of `keys.take idx ++ sep :: keys.drop idx`. -/
theorem childLo_insert_at {lo : Option K} {keys : List K} {idx : Nat} {sep : K}
    (hidx : idx ≤ keys.length) (j : Nat) :
    childLo lo (keys.take idx ++ sep :: keys.drop idx) j =
      if j ≤ idx then childLo lo keys j
      else if j = idx + 1 then some sep
      else childLo lo keys (j - 1) := by
  by_cases hj0 : j = 0
  · subst hj0; simp [childLo]
  · have hj_pos : 1 ≤ j := by omega
    unfold childLo
    rw [if_neg hj0]
    by_cases hj_le : j ≤ idx
    · rw [if_pos hj_le, if_neg hj0]
      have hlt : j - 1 < (keys.take idx).length := by simp; omega
      rw [List.getElem?_append_left hlt, List.getElem?_take_of_lt (by omega)]
    · rw [if_neg hj_le]
      by_cases hj_eq : j = idx + 1
      · rw [if_pos hj_eq]
        have heq_len : (keys.take idx).length = idx := by simp; omega
        have hge : (keys.take idx).length ≤ j - 1 := by omega
        rw [List.getElem?_append_right hge]
        have hsub : j - 1 - (keys.take idx).length = 0 := by omega
        rw [hsub]
        rfl
      · rw [if_neg hj_eq]
        have hj1_ne : j - 1 ≠ 0 := by omega
        rw [if_neg hj1_ne]
        have heq_len : (keys.take idx).length = idx := by simp; omega
        have hge : (keys.take idx).length ≤ j - 1 := by omega
        rw [List.getElem?_append_right hge]
        have hsub : j - 1 - (keys.take idx).length = (j - 2 - idx) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ, List.getElem?_drop]
        have hidx_eq : idx + (j - 2 - idx) = j - 1 - 1 := by omega
        rw [hidx_eq]

omit [LinOrd K] in
/-- Helper: `childHi` of `keys.take idx ++ sep :: keys.drop idx`. -/
theorem childHi_insert_at {hi : Option K} {keys : List K} {idx : Nat} {sep : K}
    (hidx : idx ≤ keys.length) (j : Nat) :
    childHi hi (keys.take idx ++ sep :: keys.drop idx) j =
      if j < idx then childHi hi keys j
      else if j = idx then some sep
      else childHi hi keys (j - 1) := by
  unfold childHi
  have heq_len : (keys.take idx).length = idx := by simp; omega
  by_cases hj_lt : j < idx
  · rw [if_pos hj_lt]
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj_lt]
  · rw [if_neg hj_lt]
    by_cases hj_eq : j = idx
    · rw [if_pos hj_eq]
      rw [List.getElem?_append_right (by omega)]
      have hsub : j - (keys.take idx).length = 0 := by omega
      rw [hsub]
      rfl
    · rw [if_neg hj_eq]
      rw [List.getElem?_append_right (by omega)]
      have hsub : j - (keys.take idx).length = (j - 1 - idx) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ, List.getElem?_drop]
      have hidx_eq : idx + (j - 1 - idx) = j - 1 := by omega
      rw [hidx_eq]

/-- Splitting a valid `(keys', children')` pair of length `keys'.length = 2 * branchMin + 1`
    at `mid = branchMin` produces two valid non-root branches and a promoted separator. -/
def splitBranchArrays (cfg : Config) (keys' : List K) (children' : List (Node K V)) :
    InsertRes K V :=
  if keys'.length ≤ cfg.branchCap then
    .same (.branch keys' children')
  else
    let mid := cfg.branchMin
    match keys'[mid]? with
    | some promoted =>
        let lKeys := keys'.take mid
        let rKeys := keys'.drop (mid + 1)
        let lChildren := children'.take (mid + 1)
        let rChildren := children'.drop (mid + 1)
        .split (.branch lKeys lChildren) promoted (.branch rKeys rChildren)
    | none => .same (.branch keys' children')

/-- Core proof for `splitBranchArrays`: works for ANY augmented valid `(keys', children')`
    (used by `Node.insert`, `joinTrees`, and `BulkBuilder`!). -/
theorem splitBranchArrays_spec {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {keys' : List K} {children' : List (Node K V)}
    (hlen : keys'.length + 1 = children'.length)
    (hmin : (if isRoot then 1 else cfg.branchMin) ≤ keys'.length)
    (hmax : keys'.length ≤ cfg.branchCap + 1)
    (hsort : BoundedSorted lo hi keys')
    (hch : ∀ j (hj : j < children'.length),
      WFNode cfg false h (childLo lo keys' j) (childHi hi keys' j) children'[j]) :
    (splitBranchArrays cfg keys' children').WF cfg isRoot (h + 1) lo hi ∧
    (splitBranchArrays cfg keys' children').toList = children'.flatMap Node.toList := by
  unfold splitBranchArrays
  by_cases hfit : keys'.length ≤ cfg.branchCap
  · rw [if_pos hfit]
    exact ⟨WFNode.branch hlen hmin hfit hsort hch, by simp [InsertRes.toList, Node.toList]⟩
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
    -- Left branch: keys'.take mid, children'.take (mid + 1)
    have hl_wf : WFNode cfg false (h + 1) lo (some promoted)
        (.branch (keys'.take cfg.branchMin) (children'.take (cfg.branchMin + 1))) := by
      refine WFNode.branch (by simp; omega) (by simp; omega) (by simp; omega)
        (boundedSorted_take_lt hsort hmid_lt) ?_
      intro j hj
      have hj_lt : j < cfg.branchMin + 1 := by simp at hj; omega
      have hj_c : j < children'.length := by omega
      rw [List.getElem_take]
      have hlo_eq : childLo lo (keys'.take cfg.branchMin) j = childLo lo keys' j := by
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [childLo_succ]
          rw [List.getElem?_take_of_lt (by omega)]
      have hhi_eq : childHi (some promoted) (keys'.take cfg.branchMin) j = childHi hi keys' j := by
        unfold childHi
        by_cases hj_m : j < cfg.branchMin
        · rw [List.getElem?_take_of_lt hj_m]
          have hj_k : j < keys'.length := by omega
          simp [hj_k]
        · have hjeq : j = cfg.branchMin := by omega
          subst hjeq
          have hnone : (keys'.take cfg.branchMin)[cfg.branchMin]? = none := by
            apply List.getElem?_eq_none; simp; omega
          rw [hnone, hget_mid]
      rw [hlo_eq, hhi_eq]
      exact hch j hj_c
    -- Right branch: keys'.drop (mid + 1), children'.drop (mid + 1)
    have hr_wf : WFNode cfg false (h + 1) (some promoted) hi
        (.branch (keys'.drop (cfg.branchMin + 1)) (children'.drop (cfg.branchMin + 1))) := by
      refine WFNode.branch (by simp; omega) (by simp; omega) (by simp; omega)
        (boundedSorted_drop_succ_gt hsort hmid_lt).1 ?_
      intro j hj
      have hj_c : cfg.branchMin + 1 + j < children'.length := by simp at hj; omega
      rw [List.getElem_drop]
      have hlo_eq : childLo (some promoted) (keys'.drop (cfg.branchMin + 1)) j =
          childLo lo keys' (cfg.branchMin + 1 + j) := by
        cases j with
        | zero =>
          simp only [childLo_zero, Nat.add_zero, childLo_succ_lt lo hmid_lt]
          rfl
        | succ j' =>
          have h1 : cfg.branchMin + 1 + (j' + 1) = (cfg.branchMin + 1 + j') + 1 := by omega
          rw [h1, childLo_succ, childLo_succ, List.getElem?_drop]
      have hhi_eq : childHi hi (keys'.drop (cfg.branchMin + 1)) j =
          childHi hi keys' (cfg.branchMin + 1 + j) := by
        unfold childHi
        rw [List.getElem?_drop]
      rw [hlo_eq, hhi_eq]
      exact hch (cfg.branchMin + 1 + j) hj_c
    refine ⟨⟨hprom_in, hl_wf, hr_wf⟩, ?_⟩
    simp only [InsertRes.toList, Node.toList]
    rw [← List.flatMap_append, List.take_append_drop]

/-- Replaces `children[idx]` with `(left_c, sep_c, right_c)` inside `(keys, children)`,
    splitting the branch if it overflows `cfg.branchCap`. -/
def branchInsertSplit (cfg : Config) (keys : List K) (children : List (Node K V))
    (idx : Nat) (left_c : Node K V) (sep_c : K) (right_c : Node K V) : InsertRes K V :=
  let keys' := keys.take idx ++ sep_c :: keys.drop idx
  let children' := children.take idx ++ left_c :: right_c :: children.drop (idx + 1)
  splitBranchArrays cfg keys' children'

theorem branchInsertSplit_spec {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {keys : List K} {children : List (Node K V)}
    {idx : Nat} {left_c right_c : Node K V} {sep_c : K}
    (hlen : keys.length + 1 = children.length)
    (hmin : (if isRoot then 1 else cfg.branchMin) ≤ keys.length)
    (hmax : keys.length ≤ cfg.branchCap)
    (hsort : BoundedSorted lo hi keys)
    (hch : ∀ j (hj : j < children.length),
      WFNode cfg false h (childLo lo keys j) (childHi hi keys j) children[j])
    (hidx_c : idx < children.length)
    (hsep : InBounds (childLo lo keys idx) (childHi hi keys idx) sep_c)
    (hlc : WFNode cfg false h (childLo lo keys idx) (some sep_c) left_c)
    (hrc : WFNode cfg false h (some sep_c) (childHi hi keys idx) right_c) :
    (branchInsertSplit cfg keys children idx left_c sep_c right_c).WF cfg isRoot (h + 1) lo hi ∧
    (branchInsertSplit cfg keys children idx left_c sep_c right_c).toList =
      (children.take idx).flatMap Node.toList ++
      (left_c.toList ++ right_c.toList) ++
      (children.drop (idx + 1)).flatMap Node.toList := by
  unfold branchInsertSplit
  have hidx_k : idx ≤ keys.length := by omega
  let keys' := keys.take idx ++ sep_c :: keys.drop idx
  let children' := children.take idx ++ left_c :: right_c :: children.drop (idx + 1)
  have hk'_len : keys'.length = keys.length + 1 := by
    simp only [keys', List.length_append, List.length_take, List.length_cons, List.length_drop]; omega
  have hc'_len : children'.length = children.length + 1 := by
    simp only [children', List.length_append, List.length_take, List.length_cons, List.length_drop]; omega
  have hsort' : BoundedSorted lo hi keys' :=
    boundedSorted_insert_at hsort hidx_k hsep (strictLo_of_wfNode_hi hlc)
  have hch' : ∀ j (hj : j < children'.length),
      WFNode cfg false h (childLo lo keys' j) (childHi hi keys' j) children'[j] := by
    intro j hj
    have htake_len : (children.take idx).length = idx := by simp; omega
    rw [childLo_insert_at hidx_k j, childHi_insert_at hidx_k j]
    by_cases hj_lt : j < idx
    · rw [if_pos (by omega : j ≤ idx), if_pos hj_lt]
      have hj_c : j < children.length := by omega
      have hget : children'[j] = children[j] := by
        simp only [children']
        rw [List.getElem_append_left (by omega), List.getElem_take]
      rw [hget]
      exact hch j hj_c
    · by_cases hj_eq : j = idx
      · subst hj_eq
        rw [if_pos (Nat.le_refl _), if_neg (Nat.lt_irrefl _), if_pos rfl]
        have hget : children'[j] = left_c := by
          simp only [children']
          rw [List.getElem_append_right (by omega)]
          have hsub : j - (children.take j).length = 0 := by omega
          simp only [hsub, List.getElem_cons_zero]
        rw [hget]
        exact hlc
      · by_cases hj_succ : j = idx + 1
        · subst hj_succ
          rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]
          have hget : children'[idx + 1] = right_c := by
            simp only [children']
            rw [List.getElem_append_right (by omega)]
            have hsub : idx + 1 - (children.take idx).length = 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hget]
          have hsub1 : idx + 1 - 1 = idx := by omega
          rw [hsub1]
          exact hrc
        · rw [if_neg (by omega), if_neg hj_succ, if_neg hj_lt, if_neg hj_eq]
          have hj1_c : j - 1 < children.length := by omega
          have hget : children'[j] = children[j - 1] := by
            simp only [children']
            rw [List.getElem_append_right (by omega)]
            have hsub : j - (children.take idx).length = (j - 2 - idx) + 2 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
            congr 1; omega
          rw [hget]
          exact hch (j - 1) hj1_c
  have hres := splitBranchArrays_spec (cfg := cfg) (isRoot := isRoot) (h := h)
    (lo := lo) (hi := hi) (keys' := keys') (children' := children')
    (by omega) (by omega) (by omega) hsort' hch'
  refine ⟨hres.1, ?_⟩
  rw [hres.2]
  simp only [children', List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-! ## Recursive Node Insertion and Top-Level `Tree.insert` -/

set_option linter.unusedVariables false in
/-- Recursive B+ tree insertion matching `src/insert.rs`. -/
def Node.insert (cfg : Config) : Node K V → K → V → InsertRes K V
  | .leaf entries, k, v => leafInsert cfg entries k v
  | .branch keys children, k, v =>
      let idx := searchBranchChild keys k
      match h : children[idx]? with
      | some c =>
          match c.insert cfg k v with
          | .same c' => .same (.branch keys (children.set idx c'))
          | .split l sep r => branchInsertSplit cfg keys children idx l sep r
      | none => .same (.branch keys children)
termination_by n => sizeOf n
decreasing_by
  have hmem : c ∈ children := List.mem_of_getElem? h
  have hsz : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hmem
  simp [Node.branch.sizeOf_spec]
  omega

/-- Main node-insertion theorem: preserves `WFNode` (or produces a valid split) and matches
    `alistInsert n.toList k v`. -/
theorem Node.insert_spec {cfg : Config} {isRoot : Bool} {h : Nat}
    {lo hi : Option K} {n : Node K V} {k : K} {v : V}
    (hwf : WFNode cfg isRoot h lo hi n) (hk : InBounds lo hi k) :
    (n.insert cfg k v).WF cfg isRoot h lo hi ∧
    (n.insert cfg k v).toList = alistInsert n.toList k v := by
  induction hwf with
  | @leaf isRoot' lo' hi' entries hmin hmax hsort =>
    rw [Node.insert]
    simpa [Node.toList] using leafInsert_spec hmin hmax hsort hk
  | @branch isRoot' h' lo' hi' keys children hlen hmin hmax hsort hch ih =>
    let idx := searchBranchChild keys k
    have hidx_le : idx ≤ keys.length := searchBranchChild_le keys k
    have hidx_c : idx < children.length := by omega
    have hk_child : InBounds (childLo lo' keys idx) (childHi hi' keys idx) k :=
      searchBranchChild_inBounds hsort.1 hk
    have hget_c : children[idx]? = some children[idx] := List.getElem?_eq_getElem hidx_c
    have hih := ih idx hidx_c hk_child
    have ⟨hleft_lt, hright_gt⟩ := branch_entries_around_child hlen hsort hch hidx_c hk_child
    have hflat : (Node.branch keys children).toList =
        (children.take idx).flatMap Node.toList ++
        children[idx].toList ++
        (children.drop (idx + 1)).flatMap Node.toList := by
      simpa [Node.toList] using flatMap_split_at hidx_c
    have halist : alistInsert (Node.branch keys children).toList k v =
        (children.take idx).flatMap Node.toList ++
        alistInsert children[idx].toList k v ++
        (children.drop (idx + 1)).flatMap Node.toList := by
      rw [hflat, alistInsert_append_left hright_gt, alistInsert_append_right hleft_lt]
    rw [Node.insert]
    split
    · rename_i c hc
      rw [hget_c] at hc
      injection hc with hc_eq
      subst hc_eq
      cases hres : children[idx].insert cfg k v with
      | same c' =>
        rw [hres] at hih
        rcases hih with ⟨hc'_wf, hc'_list⟩
        have hch' : ∀ j (hj : j < (children.set idx c').length),
            WFNode cfg false h' (childLo lo' keys j) (childHi hi' keys j) (children.set idx c')[j] := by
          intro j hj
          rw [List.length_set] at hj
          by_cases hji : j = idx
          · subst hji; rw [List.getElem_set_self]; exact hc'_wf
          · rw [List.getElem_set_ne (Ne.symm hji)]; exact hch j hj
        refine ⟨WFNode.branch (by simp; omega) hmin hmax hsort hch', ?_⟩
        rw [halist]
        have hset_eq : children.set idx c' =
            children.take idx ++ c' :: children.drop (idx + 1) := by
          apply List.ext_getElem
          · simp; omega
          · intro j hj1 hj2
            have htake_len : (children.take idx).length = idx := by simp; omega
            by_cases hlt : j < idx
            · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega), List.getElem_take]
            · by_cases heq : j = idx
              · subst heq
                rw [List.getElem_set_self, List.getElem_append_right (by omega)]
                have hsub : idx - (children.take idx).length = 0 := by omega
                simp only [hsub, List.getElem_cons_zero]
              · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega)]
                have hsub : j - (children.take idx).length = (j - 1 - idx) + 1 := by omega
                simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
                congr 1; omega
        simp only [InsertRes.toList, Node.toList]
        rw [hset_eq, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
        simpa [InsertRes.toList] using congrArg (fun x =>
          (children.take idx).flatMap Node.toList ++ x ++ (children.drop (idx + 1)).flatMap Node.toList)
          hc'_list
      | split l sep r =>
        rw [hres] at hih
        rcases hih with ⟨⟨hsep, hl_wf, hr_wf⟩, hlr_list⟩
        have hbis := branchInsertSplit_spec hlen hmin hmax hsort hch hidx_c hsep hl_wf hr_wf
        refine ⟨hbis.1, ?_⟩
        rw [hbis.2, halist]
        simpa [InsertRes.toList] using congrArg (fun x =>
          (children.take idx).flatMap Node.toList ++ x ++ (children.drop (idx + 1)).flatMap Node.toList)
          hlr_list
    · rename_i hnone
      rw [hget_c] at hnone
      simp at hnone

/-- Top-level `Tree.insert` matching `BPlusTreeMap::insert`. -/
def Tree.insert (cfg : Config) (t : Tree K V) (k : K) (v : V) : Tree K V :=
  match t.root with
  | none => ⟨some (.leaf [(k, v)])⟩
  | some r =>
      match r.insert cfg k v with
      | .same r' => ⟨some r'⟩
      | .split l sep r' => ⟨some (.branch [sep] [l, r'])⟩

/-- Top-level insertion returning both the previous value (if any) and the updated tree. -/
def Tree.insertWithOld (cfg : Config) (t : Tree K V) (k : K) (v : V) : Option V × Tree K V :=
  (t.get k, t.insert cfg k v)

theorem Tree.insert_wf {cfg : Config} {t : Tree K V} (hwf : t.WF cfg) (k : K) (v : V) :
    (t.insert cfg k v).WF cfg := by
  unfold Tree.WF at hwf ⊢
  unfold Tree.insert
  cases hroot : t.root with
  | none =>
    refine ⟨0, WFNode.leaf (by simp) (by have := cfg.hLeafCap; simp; omega)
      (boundedSorted_singleton ⟨trivial, trivial⟩)⟩
  | some r =>
    rw [hroot] at hwf
    rcases hwf with ⟨h, hr⟩
    have hspec := (Node.insert_spec (k := k) (v := v) hr ⟨trivial, trivial⟩).1
    dsimp only
    cases hres : r.insert cfg k v with
    | same r' =>
      rw [hres] at hspec
      exact ⟨h, hspec⟩
    | split l sep r' =>
      rw [hres] at hspec
      rcases hspec with ⟨hsep, hl, hr'⟩
      refine ⟨h + 1, WFNode.branch rfl (by simp) (by have := cfg.hBranchCap; simp; omega)
        (boundedSorted_singleton hsep) ?_⟩
      intro j hj
      match j with
      | 0 => exact hl
      | 1 => exact hr'
      | _ + 2 => simp at hj; omega

theorem Tree.insert_toList {cfg : Config} {t : Tree K V} (hwf : t.WF cfg) (k : K) (v : V) :
    (t.insert cfg k v).toList = alistInsert t.toList k v := by
  unfold Tree.WF at hwf
  unfold Tree.insert Tree.toList
  cases hroot : t.root with
  | none => simp [Node.toList, alistInsert]
  | some r =>
    rw [hroot] at hwf
    rcases hwf with ⟨h, hr⟩
    have hspec := (Node.insert_spec (k := k) (v := v) hr ⟨trivial, trivial⟩).2
    dsimp only
    cases hres : r.insert cfg k v with
    | same r' =>
      rw [hres] at hspec
      exact hspec
    | split l sep r' =>
      rw [hres] at hspec
      simpa [Node.toList, InsertRes.toList] using hspec

theorem Tree.get_insert_self {cfg : Config} {t : Tree K V} (hwf : t.WF cfg) (k : K) (v : V) :
    (t.insert cfg k v).get k = some v := by
  rw [Tree.get_eq_alistGet (Tree.insert_wf hwf k v), Tree.insert_toList hwf]
  exact alistGet_insert_self (Tree.toList_strictSorted hwf)

theorem Tree.get_insert_ne {cfg : Config} {t : Tree K V} (hwf : t.WF cfg)
    {k k' : K} (hne : k' ≠ k) (v : V) :
    (t.insert cfg k v).get k' = t.get k' := by
  rw [Tree.get_eq_alistGet (Tree.insert_wf hwf k v), Tree.insert_toList hwf,
      Tree.get_eq_alistGet hwf]
  exact alistGet_insert_ne hne

theorem Tree.insertWithOld_fst {cfg : Config} {t : Tree K V} (hwf : t.WF cfg) (k : K) (v : V) :
    (t.insertWithOld cfg k v).1 = alistGet t.toList k :=
  Tree.get_eq_alistGet hwf k

end Insert

end BPlusTree
