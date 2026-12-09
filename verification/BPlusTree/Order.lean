/-!
# Strict Linear Orders, Fence-Bounded Sorted Lists, and Reference Map Semantics

This module defines the minimal order abstraction (`LinOrd`, matching Rust's `Ord`),
fence-bounded strictly sorted key lists (`BoundedSorted`), and the denotational
specification for a sorted map (`alistGet`, `alistInsert`, `alistRemove`,
`alistSplitOff`, `alistRange`) together with decomposition lemmas over list
concatenation.
-/

namespace BPlusTree

/-- Strict total order matching Rust's `core::cmp::Ord`. -/
class LinOrd (K : Type) extends LT K where
  decEq : DecidableEq K
  decLt : DecidableRel (fun a b : K => a < b)
  lt_irrefl : ∀ a : K, ¬ (a < a)
  lt_trans : ∀ {a b c : K}, a < b → b < c → a < c
  lt_trichotomy : ∀ a b : K, a < b ∨ a = b ∨ b < a

attribute [instance] LinOrd.decEq LinOrd.decLt

section OrderProps

variable {K : Type} [LinOrd K]

instance : LE K where
  le a b := a < b ∨ a = b

instance : DecidableRel (fun a b : K => a ≤ b) :=
  fun a b => inferInstanceAs (Decidable (a < b ∨ a = b))

theorem lt_asymm {a b : K} (h : a < b) : ¬ (b < a) :=
  fun h' => LinOrd.lt_irrefl a (LinOrd.lt_trans h h')

theorem ne_of_lt {a b : K} (h : a < b) : a ≠ b :=
  fun heq => LinOrd.lt_irrefl a (heq ▸ h)

theorem ne_of_gt {a b : K} (h : a < b) : b ≠ a :=
  (ne_of_lt h).symm

theorem le_refl (a : K) : a ≤ a := Or.inr rfl

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b := Or.inl h

theorem le_of_eq {a b : K} (h : a = b) : a ≤ b := Or.inr h

theorem le_trans {a b c : K} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (LinOrd.lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem lt_of_lt_of_le {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases h2 with h2 | rfl
  · exact LinOrd.lt_trans h1 h2
  · exact h1

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases h1 with h1 | rfl
  · exact LinOrd.lt_trans h1 h2
  · exact h2

theorem le_antisymm {a b : K} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact absurd h2 (lt_asymm h1)
    · rfl
  · rfl

theorem le_of_not_lt {a b : K} (h : ¬ (a < b)) : b ≤ a := by
  rcases LinOrd.lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hlt h
  · exact le_refl a
  · exact le_of_lt hgt

theorem not_lt_of_le {a b : K} (h : a ≤ b) : ¬ (b < a) := by
  rcases h with h | rfl
  · exact lt_asymm h
  · exact LinOrd.lt_irrefl a

theorem lt_of_not_le {a b : K} (h : ¬ (a ≤ b)) : b < a := by
  rcases LinOrd.lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd (le_of_lt hlt) h
  · exact absurd (le_refl a) h
  · exact hgt

theorem not_le_of_lt {a b : K} (h : a < b) : ¬ (b ≤ a) := by
  intro hle
  exact not_lt_of_le hle h

theorem lt_of_le_of_ne {a b : K} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := by
  rcases h1 with hlt | rfl
  · exact hlt
  · exact absurd rfl h2

end OrderProps

instance : LinOrd Nat where
  decEq := inferInstance
  decLt := inferInstance
  lt_irrefl := Nat.lt_irrefl
  lt_trans := Nat.lt_trans
  lt_trichotomy a b := by
    by_cases h1 : a < b
    · exact Or.inl h1
    · by_cases h2 : a = b
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by omega))

/-! ## Fence Bounds (`lo ≤ x < hi`) -/

section Bounds

variable {K : Type} [LinOrd K]

def LoBound (lo : Option K) (x : K) : Prop :=
  match lo with
  | none => True
  | some l => l ≤ x

def HiBound (hi : Option K) (x : K) : Prop :=
  match hi with
  | none => True
  | some u => x < u

def InBounds (lo hi : Option K) (x : K) : Prop :=
  LoBound lo x ∧ HiBound hi x

def LoLe (lo₁ lo₂ : Option K) : Prop :=
  ∀ x : K, LoBound lo₂ x → LoBound lo₁ x

def HiLe (hi₁ hi₂ : Option K) : Prop :=
  ∀ x : K, HiBound hi₁ x → HiBound hi₂ x

theorem loLe_refl (lo : Option K) : LoLe lo lo := fun _ h => h
theorem hiLe_refl (hi : Option K) : HiLe hi hi := fun _ h => h
theorem loLe_none (lo : Option K) : LoLe none lo := fun _ _ => trivial
theorem hiLe_none (hi : Option K) : HiLe hi none := fun _ _ => trivial

theorem loLe_some_of_le {a b : K} (h : a ≤ b) : LoLe (some a) (some b) :=
  fun _ hx => le_trans h hx

theorem loLe_of_loBound {lo : Option K} {s : K} (h : LoBound lo s) : LoLe lo (some s) := by
  cases lo with
  | none => exact loLe_none _
  | some l => exact loLe_some_of_le h

theorem hiLe_some_of_le {a b : K} (h : a ≤ b) : HiLe (some a) (some b) :=
  fun _ hx => lt_of_lt_of_le hx h

theorem hiLe_of_hiBound {hi : Option K} {s : K} (h : HiBound hi s) : HiLe (some s) hi := by
  cases hi with
  | none => exact hiLe_none _
  | some u => exact hiLe_some_of_le (le_of_lt h)

theorem inBounds_weaken {lo lo' hi hi' : Option K} {x : K}
    (hlo : LoLe lo' lo) (hhi : HiLe hi hi') (hx : InBounds lo hi x) :
    InBounds lo' hi' x :=
  ⟨hlo x hx.1, hhi x hx.2⟩

end Bounds

/-! ## Strictly Sorted and Fence-Bounded Key Lists -/

section Sorted

variable {K : Type} [LinOrd K]

def StrictSorted : List K → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ StrictSorted xs

def BoundedSorted (lo hi : Option K) (ks : List K) : Prop :=
  StrictSorted ks ∧ ∀ x ∈ ks, InBounds lo hi x

theorem strictSorted_nil : StrictSorted ([] : List K) := trivial

theorem strictSorted_singleton (x : K) : StrictSorted [x] :=
  ⟨(fun _ h => nomatch h), trivial⟩

theorem strictSorted_cons {x : K} {xs : List K} :
    StrictSorted (x :: xs) ↔ (∀ y ∈ xs, x < y) ∧ StrictSorted xs := Iff.rfl

theorem strictSorted_append {xs ys : List K} :
    StrictSorted (xs ++ ys) ↔
      StrictSorted xs ∧ StrictSorted ys ∧ (∀ x ∈ xs, ∀ y ∈ ys, x < y) := by
  induction xs with
  | nil =>
    simp [StrictSorted]
  | cons a as ih =>
    simp only [List.cons_append, strictSorted_cons, List.mem_append, List.mem_cons, ih]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨fun y hy => h1 y (Or.inl hy), h2⟩, h3, ?_⟩
      intro x hx y hy
      rcases hx with rfl | hx
      · exact h1 y (Or.inr hy)
      · exact h4 x hx y hy
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨?_, h2, h3, fun x hx y hy => h4 x (Or.inr hx) y hy⟩
      intro y hy
      rcases hy with hy | hy
      · exact h1 y hy
      · exact h4 a (Or.inl rfl) y hy

theorem strictSorted_of_append_left {xs ys : List K} (h : StrictSorted (xs ++ ys)) :
    StrictSorted xs :=
  (strictSorted_append.mp h).1

theorem strictSorted_of_append_right {xs ys : List K} (h : StrictSorted (xs ++ ys)) :
    StrictSorted ys :=
  (strictSorted_append.mp h).2.1

theorem strictSorted_take {xs : List K} (n : Nat) (h : StrictSorted xs) :
    StrictSorted (xs.take n) := by
  have hEq : xs.take n ++ xs.drop n = xs := List.take_append_drop n xs
  rw [← hEq] at h
  exact strictSorted_of_append_left h

theorem strictSorted_drop {xs : List K} (n : Nat) (h : StrictSorted xs) :
    StrictSorted (xs.drop n) := by
  have hEq : xs.take n ++ xs.drop n = xs := List.take_append_drop n xs
  rw [← hEq] at h
  exact strictSorted_of_append_right h

theorem strictSorted_getElem_lt {xs : List K} (h : StrictSorted xs)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : i < j) :
    xs[i] < xs[j] := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < as.length := by simp at hj; omega
        exact h.1 as[j'] (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact ih h.2 (by simp at hi; omega) (by simp at hj; omega) (by omega)

theorem strictSorted_getElem_le {xs : List K} (h : StrictSorted xs)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) :
    xs[i] ≤ xs[j] := by
  by_cases heq : i = j
  · subst heq; exact le_refl _
  · exact le_of_lt (strictSorted_getElem_lt h hi hj (by omega))

theorem strictSorted_tail_gt {a : K} {as : List K} (h : StrictSorted (a :: as))
    {x : K} (hx : x ∈ as) : a < x := h.1 x hx

theorem strictSorted_of_getElem {xs : List K}
    (h : ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i] < xs[j]) :
    StrictSorted xs := by
  induction xs with
  | nil => trivial
  | cons a as ih =>
    constructor
    · intro y hy
      rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
      exact h 0 (j + 1) (by simp) (by simp; omega) (by omega)
    · apply ih
      intro i j hi hj hij
      exact h (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)

theorem boundedSorted_nil (lo hi : Option K) : BoundedSorted lo hi ([] : List K) :=
  ⟨trivial, fun _ h => nomatch h⟩

theorem boundedSorted_singleton {lo hi : Option K} {x : K} (hx : InBounds lo hi x) :
    BoundedSorted lo hi [x] := by
  refine ⟨strictSorted_singleton x, ?_⟩
  intro y hy
  simp at hy
  exact hy ▸ hx

theorem boundedSorted_weaken {lo lo' hi hi' : Option K} {ks : List K}
    (hlo : LoLe lo' lo) (hhi : HiLe hi hi') (h : BoundedSorted lo hi ks) :
    BoundedSorted lo' hi' ks :=
  ⟨h.1, fun x hx => inBounds_weaken hlo hhi (h.2 x hx)⟩

theorem boundedSorted_append {lo hi : Option K} {s : K} {xs ys : List K}
    (hxs : BoundedSorted lo (some s) xs)
    (hys : BoundedSorted (some s) hi ys)
    (hlo : LoBound lo s) (hhi : HiBound hi s) :
    BoundedSorted lo hi (xs ++ ys) := by
  refine ⟨strictSorted_append.mpr ⟨hxs.1, hys.1, ?_⟩, ?_⟩
  · intro x hx y hy
    exact lt_of_lt_of_le (hxs.2 x hx).2 (hys.2 y hy).1
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact inBounds_weaken (loLe_refl lo) (hiLe_of_hiBound hhi) (hxs.2 x hx)
    · exact inBounds_weaken (loLe_of_loBound hlo) (hiLe_refl hi) (hys.2 x hx)

theorem boundedSorted_append_no_sep {lo hi : Option K} {s : K} {xs ys : List K}
    (hxs : BoundedSorted lo (some s) xs)
    (hys : BoundedSorted (some s) hi ys)
    (hxs_hi : ∀ x ∈ xs, HiBound hi x)
    (hys_lo : ∀ y ∈ ys, LoBound lo y) :
    BoundedSorted lo hi (xs ++ ys) := by
  refine ⟨strictSorted_append.mpr ⟨hxs.1, hys.1, ?_⟩, ?_⟩
  · intro x hx y hy
    exact lt_of_lt_of_le (hxs.2 x hx).2 (hys.2 y hy).1
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨(hxs.2 x hx).1, hxs_hi x hx⟩
    · exact ⟨hys_lo x hx, (hys.2 x hx).2⟩

theorem boundedSorted_append_sep {lo hi : Option K} {s : K} {xs ys : List K}
    (hxs : BoundedSorted lo (some s) xs)
    (hs : InBounds lo hi s)
    (hys : BoundedSorted (some s) hi ys)
    (hys_gt : ∀ y ∈ ys, s < y) :
    BoundedSorted lo hi (xs ++ s :: ys) := by
  have hcons : BoundedSorted (some s) hi (s :: ys) := by
    refine ⟨⟨hys_gt, hys.1⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨le_refl _, hs.2⟩
    · exact hys.2 x hx
  exact boundedSorted_append hxs hcons hs.1 hs.2

theorem boundedSorted_take {lo hi : Option K} {ks : List K} (n : Nat)
    (h : BoundedSorted lo hi ks) : BoundedSorted lo hi (ks.take n) :=
  ⟨strictSorted_take n h.1, fun x hx => h.2 x (List.mem_of_mem_take hx)⟩

theorem boundedSorted_drop {lo hi : Option K} {ks : List K} (n : Nat)
    (h : BoundedSorted lo hi ks) : BoundedSorted lo hi (ks.drop n) :=
  ⟨strictSorted_drop n h.1, fun x hx => h.2 x (List.mem_of_mem_drop hx)⟩

theorem boundedSorted_take_lt {lo hi : Option K} {ks : List K} {n : Nat}
    (h : BoundedSorted lo hi ks) (hn : n < ks.length) :
    BoundedSorted lo (some ks[n]) (ks.take n) := by
  refine ⟨strictSorted_take n h.1, ?_⟩
  intro x hx
  rcases List.getElem_of_mem hx with ⟨i, hi_len, rfl⟩
  have hi' : i < n := by simp at hi_len; omega
  have hi_ks : i < ks.length := by omega
  rw [List.getElem_take]
  exact ⟨(h.2 ks[i] (List.getElem_mem hi_ks)).1, strictSorted_getElem_lt h.1 hi_ks hn hi'⟩

theorem boundedSorted_drop_ge {lo hi : Option K} {ks : List K} {n : Nat}
    (h : BoundedSorted lo hi ks) (hn : n < ks.length) :
    BoundedSorted (some ks[n]) hi (ks.drop n) := by
  refine ⟨strictSorted_drop n h.1, ?_⟩
  intro x hx
  rcases List.getElem_of_mem hx with ⟨i, hi_len, rfl⟩
  have hni : n + i < ks.length := by simp at hi_len; omega
  rw [List.getElem_drop]
  exact ⟨strictSorted_getElem_le h.1 hn hni (by omega), (h.2 ks[n + i] (List.getElem_mem hni)).2⟩

theorem boundedSorted_drop_succ_gt {lo hi : Option K} {ks : List K} {n : Nat}
    (h : BoundedSorted lo hi ks) (hn : n < ks.length) :
    BoundedSorted (some ks[n]) hi (ks.drop (n + 1)) ∧ ∀ y ∈ ks.drop (n + 1), ks[n] < y := by
  have hgt : ∀ y ∈ ks.drop (n + 1), ks[n] < y := by
    intro y hy
    rcases List.getElem_of_mem hy with ⟨i, hi_len, rfl⟩
    have hni : n + 1 + i < ks.length := by simp at hi_len; omega
    rw [List.getElem_drop]
    exact strictSorted_getElem_lt h.1 hn hni (by omega)
  refine ⟨⟨strictSorted_drop (n + 1) h.1, ?_⟩, hgt⟩
  intro y hy
  exact ⟨le_of_lt (hgt y hy), (h.2 y (List.mem_of_mem_drop hy)).2⟩

end Sorted

/-! ## Reference Association List Semantics -/

section AssocList

variable {K V : Type} [LinOrd K]

/-- Lookup by key in a sorted association list. -/
def alistGet : List (K × V) → K → Option V
  | [], _ => none
  | (k', v') :: rest, k =>
      if k = k' then some v' else alistGet rest k

/-- Insert `(k, v)` into a sorted association list.
    If `k` is already present, replaces its value while preserving the existing key
    (matching Rust's `BTreeMap::insert`). -/
def alistInsert : List (K × V) → K → V → List (K × V)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
      if k < k' then (k, v) :: (k', v') :: rest
      else if k = k' then (k', v) :: rest
      else (k', v') :: alistInsert rest k v

/-- Remove `k` from a sorted association list. -/
def alistRemove : List (K × V) → K → List (K × V)
  | [], _ => []
  | (k', v') :: rest, k =>
      if k = k' then rest
      else (k', v') :: alistRemove rest k

/-- Lookup the stored `(K, V)` entry for `k`. -/
def alistGetEntry : List (K × V) → K → Option (K × V)
  | [], _ => none
  | (k', v') :: rest, k =>
      if k = k' then some (k', v') else alistGetEntry rest k

/-- Split a sorted association list into `(keys < k, keys ≥ k)`. -/
def alistSplitOff (l : List (K × V)) (k : K) : List (K × V) × List (K × V) :=
  (l.filter (fun p => decide (p.1 < k)), l.filter (fun p => !decide (p.1 < k)))

/-- Range bound matching `core::ops::Bound<K>`. -/
inductive Bound (K : Type) where
  | unbounded
  | included (k : K)
  | excluded (k : K)

def satisfiesLo (b : Bound K) (k : K) : Bool :=
  match b with
  | .unbounded => true
  | .included lo => decide (lo ≤ k)
  | .excluded lo => decide (lo < k)

def satisfiesHi (b : Bound K) (k : K) : Bool :=
  match b with
  | .unbounded => true
  | .included hi => decide (k ≤ hi)
  | .excluded hi => decide (k < hi)

/-- Reference range filter on a sorted association list. -/
def alistRange (lo hi : Bound K) (l : List (K × V)) : List (K × V) :=
  l.filter (fun p => satisfiesLo lo p.1 && satisfiesHi hi p.1)

theorem alistGet_none_of_not_mem {l : List (K × V)} {k : K}
    (h : ∀ p ∈ l, p.1 ≠ k) : alistGet l k = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [alistGet]
    have hne : k ≠ p.1 := (h p (List.mem_cons_self ..)).symm
    simp only [hne, ↓reduceIte]
    exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))

theorem alistGet_append {l₁ l₂ : List (K × V)} {k : K} :
    alistGet (l₁ ++ l₂) k = (alistGet l₁ k).or (alistGet l₂ k) := by
  induction l₁ with
  | nil => simp [alistGet]
  | cons p ps ih =>
    simp only [List.cons_append, alistGet]
    split
    · rfl
    · exact ih

theorem alistGet_append_left {l₁ l₂ : List (K × V)} {k : K}
    (h : ∀ p ∈ l₂, p.1 ≠ k) :
    alistGet (l₁ ++ l₂) k = alistGet l₁ k := by
  rw [alistGet_append, alistGet_none_of_not_mem h]
  cases alistGet l₁ k <;> rfl

theorem alistGet_append_right {l₁ l₂ : List (K × V)} {k : K}
    (h : ∀ p ∈ l₁, p.1 ≠ k) :
    alistGet (l₁ ++ l₂) k = alistGet l₂ k := by
  rw [alistGet_append, alistGet_none_of_not_mem h]
  rfl

theorem alistGetEntry_append_left {l₁ l₂ : List (K × V)} {k : K}
    (h : ∀ p ∈ l₂, p.1 ≠ k) :
    alistGetEntry (l₁ ++ l₂) k = alistGetEntry l₁ k := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, alistGetEntry]
    induction l₂ with
    | nil => rfl
    | cons p ps ih =>
      simp only [alistGetEntry]
      have hne : k ≠ p.1 := (h p (List.mem_cons_self ..)).symm
      simp only [hne, ↓reduceIte]
      exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))
  | cons p ps ih =>
    simp only [List.cons_append, alistGetEntry]
    split
    · rfl
    · exact ih

theorem alistGetEntry_append_right {l₁ l₂ : List (K × V)} {k : K}
    (h : ∀ p ∈ l₁, p.1 ≠ k) :
    alistGetEntry (l₁ ++ l₂) k = alistGetEntry l₂ k := by
  induction l₁ with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, alistGetEntry]
    have hne : k ≠ p.1 := (h p (List.mem_cons_self ..)).symm
    simp only [hne, ↓reduceIte]
    exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))

theorem alistGetEntry_map_snd (l : List (K × V)) (k : K) :
    (alistGetEntry l k).map Prod.snd = alistGet l k := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [alistGetEntry, alistGet]
    split <;> simp [ih]

theorem alistInsert_append_left {l₁ l₂ : List (K × V)} {k : K} {v : V}
    (h : ∀ p ∈ l₂, k < p.1) :
    alistInsert (l₁ ++ l₂) k v = alistInsert l₁ k v ++ l₂ := by
  induction l₁ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons p ps =>
      simp only [List.nil_append, alistInsert, List.singleton_append]
      have hlt : k < p.1 := h p (List.mem_cons_self ..)
      simp [hlt]
  | cons p ps ih =>
    simp only [List.cons_append, alistInsert]
    split
    · rfl
    · split
      · rfl
      · simp [ih]

theorem alistInsert_append_right {l₁ l₂ : List (K × V)} {k : K} {v : V}
    (h : ∀ p ∈ l₁, p.1 < k) :
    alistInsert (l₁ ++ l₂) k v = l₁ ++ alistInsert l₂ k v := by
  induction l₁ with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, alistInsert]
    have hlt : p.1 < k := h p (List.mem_cons_self ..)
    have h1 : ¬ (k < p.1) := lt_asymm hlt
    have h2 : ¬ (k = p.1) := ne_of_gt hlt
    simp only [h1, h2, ↓reduceIte]
    congr 1
    exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))

theorem alistRemove_none_of_not_mem {l : List (K × V)} {k : K}
    (h : ∀ p ∈ l, p.1 ≠ k) : alistRemove l k = l := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [alistRemove]
    have hne : k ≠ p.1 := (h p (List.mem_cons_self ..)).symm
    simp only [hne, ↓reduceIte]
    congr 1
    exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))

theorem alistRemove_append {l₁ l₂ : List (K × V)} {k : K}
    (h : ∀ p ∈ l₁, ∀ q ∈ l₂, p.1 ≠ q.1) :
    alistRemove (l₁ ++ l₂) k = alistRemove l₁ k ++ alistRemove l₂ k := by
  induction l₁ with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, alistRemove]
    by_cases heq : k = p.1
    · subst heq
      simp only [↓reduceIte]
      have h2 : ∀ q ∈ l₂, q.1 ≠ p.1 := fun q hq => (h p (List.mem_cons_self ..) q hq).symm
      rw [alistRemove_none_of_not_mem h2]
    · simp only [heq, ↓reduceIte, List.cons_append]
      congr 1
      exact ih (fun x hx y hy => h x (List.mem_cons_of_mem p hx) y hy)

theorem alistRemove_append_left {l₁ l₂ : List (K × V)} {k : K}
    (h : ∀ p ∈ l₂, p.1 ≠ k) :
    alistRemove (l₁ ++ l₂) k = alistRemove l₁ k ++ l₂ := by
  induction l₁ with
  | nil =>
    simp [alistRemove, alistRemove_none_of_not_mem h]
  | cons p ps ih =>
    simp only [List.cons_append, alistRemove]
    split
    · rfl
    · simp [ih]

theorem alistRemove_append_right {l₁ l₂ : List (K × V)} {k : K}
    (h : ∀ p ∈ l₁, p.1 ≠ k) :
    alistRemove (l₁ ++ l₂) k = l₁ ++ alistRemove l₂ k := by
  induction l₁ with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, alistRemove]
    have hne : k ≠ p.1 := (h p (List.mem_cons_self ..)).symm
    simp only [hne, ↓reduceIte, List.cons_append]
    congr 1
    exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))

theorem alistInsert_keys_mem {l : List (K × V)} {k : K} {v : V} {x : K} :
    x ∈ (alistInsert l k v).map Prod.fst ↔ x = k ∨ x ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [alistInsert]
  | cons p ps ih =>
    simp only [alistInsert]
    by_cases hlt : k < p.1
    · simp [hlt]
    · by_cases heq : k = p.1
      · rw [if_neg hlt, if_pos heq]
        subst heq
        simp only [List.map_cons, List.mem_cons]
        constructor
        · intro h; rcases h with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · intro h; rcases h with rfl | rfl | h
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr h
      · rw [if_neg hlt, if_neg heq]
        simp only [List.map_cons, List.mem_cons, ih]
        constructor
        · intro h; rcases h with rfl | rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · intro h; rcases h with rfl | rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

theorem alistInsert_boundedSorted {lo hi : Option K} {l : List (K × V)} {k : K} {v : V}
    (hl : BoundedSorted lo hi (l.map Prod.fst)) (hk : InBounds lo hi k) :
    BoundedSorted lo hi ((alistInsert l k v).map Prod.fst) := by
  induction l with
  | nil =>
    exact boundedSorted_singleton hk
  | cons p ps ih =>
    simp only [alistInsert]
    have hp_bound : InBounds lo hi p.1 := hl.2 p.1 (by simp)
    have hps : BoundedSorted lo hi (ps.map Prod.fst) :=
      ⟨hl.1.2, fun x hx => hl.2 x (List.mem_cons_of_mem _ hx)⟩
    by_cases hlt : k < p.1
    · simp only [hlt, ↓reduceIte, List.map_cons]
      refine ⟨⟨?_, hl.1⟩, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hlt
        · exact LinOrd.lt_trans hlt (hl.1.1 y hy)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hk
        · exact hl.2 x hx
    · by_cases heq : k = p.1
      · rw [if_neg hlt, if_pos heq]
        exact hl
      · rw [if_neg hlt, if_neg heq]
        simp only [List.map_cons]
        have hgt : p.1 < k := lt_of_le_of_ne (le_of_not_lt hlt) (Ne.symm heq)
        have ih' := ih hps
        refine ⟨⟨?_, ih'.1⟩, ?_⟩
        · intro y hy
          rw [alistInsert_keys_mem] at hy
          rcases hy with rfl | hy
          · exact hgt
          · exact hl.1.1 y hy
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hp_bound
          · exact ih'.2 x hx

theorem alistRemove_keys_sub {l : List (K × V)} {k : K} {x : K}
    (hx : x ∈ (alistRemove l k).map Prod.fst) : x ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [alistRemove] at hx
  | cons p ps ih =>
    simp only [alistRemove] at hx
    split at hx
    · exact List.mem_cons_of_mem _ hx
    · simp only [List.map_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (ih hx)

theorem alistRemove_boundedSorted {lo hi : Option K} {l : List (K × V)} {k : K}
    (hl : BoundedSorted lo hi (l.map Prod.fst)) :
    BoundedSorted lo hi ((alistRemove l k).map Prod.fst) := by
  induction l with
  | nil => exact boundedSorted_nil lo hi
  | cons p ps ih =>
    simp only [alistRemove]
    have hps : BoundedSorted lo hi (ps.map Prod.fst) :=
      ⟨hl.1.2, fun x hx => hl.2 x (List.mem_cons_of_mem _ hx)⟩
    split
    · exact hps
    · have ih' := ih hps
      refine ⟨⟨?_, ih'.1⟩, ?_⟩
      · intro y hy
        exact hl.1.1 y (alistRemove_keys_sub hy)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hl.2 p.1 (by simp)
        · exact ih'.2 x hx

theorem alistGet_insert_self {l : List (K × V)} {k : K} {v : V}
    (hl : StrictSorted (l.map Prod.fst)) :
    alistGet (alistInsert l k v) k = some v := by
  induction l with
  | nil => simp [alistInsert, alistGet]
  | cons p ps ih =>
    simp only [alistInsert]
    by_cases hlt : k < p.1
    · simp [hlt, alistGet]
    · by_cases heq : k = p.1
      · rw [if_neg hlt, if_pos heq]
        simp [alistGet, heq]
      · rw [if_neg hlt, if_neg heq]
        simp only [alistGet, heq, ↓reduceIte]
        exact ih hl.2

theorem alistGet_insert_ne {l : List (K × V)} {k k' : K} {v : V}
    (hne : k' ≠ k) :
    alistGet (alistInsert l k v) k' = alistGet l k' := by
  induction l with
  | nil => simp [alistInsert, alistGet, hne]
  | cons p ps ih =>
    simp only [alistInsert]
    by_cases hlt : k < p.1
    · simp [hlt, alistGet, hne]
    · by_cases heq : k = p.1
      · rw [if_neg hlt, if_pos heq]
        have hne' : k' ≠ p.1 := heq ▸ hne
        simp [alistGet, hne']
      · rw [if_neg hlt, if_neg heq]
        simp only [alistGet]
        split
        · rfl
        · exact ih

theorem alistGet_remove_self {l : List (K × V)} {k : K}
    (hl : StrictSorted (l.map Prod.fst)) :
    alistGet (alistRemove l k) k = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [alistRemove]
    by_cases heq : k = p.1
    · subst heq
      simp only [↓reduceIte]
      apply alistGet_none_of_not_mem
      intro q hq
      exact ne_of_gt (hl.1 q.1 (List.mem_map_of_mem hq))
    · simp only [heq, ↓reduceIte, alistGet]
      exact ih hl.2

theorem alistGet_remove_ne {l : List (K × V)} {k k' : K}
    (hne : k' ≠ k) :
    alistGet (alistRemove l k) k' = alistGet l k' := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [alistRemove]
    by_cases heq : k = p.1
    · have hne' : k' ≠ p.1 := heq ▸ hne
      simp [heq, alistGet, hne']
    · simp only [heq, ↓reduceIte, alistGet]
      split
      · rfl
      · exact ih

theorem alistSplitOff_append {l₁ l₂ : List (K × V)} {k : K} :
    alistSplitOff (l₁ ++ l₂) k =
      ((alistSplitOff l₁ k).1 ++ (alistSplitOff l₂ k).1,
       (alistSplitOff l₁ k).2 ++ (alistSplitOff l₂ k).2) := by
  simp [alistSplitOff, List.filter_append]

theorem alistSplitOff_all_lt {l : List (K × V)} {k : K}
    (h : ∀ p ∈ l, p.1 < k) : alistSplitOff l k = (l, []) := by
  unfold alistSplitOff
  have h1 : l.filter (fun p => decide (p.1 < k)) = l := by
    apply List.filter_eq_self.mpr
    intro p hp; simp [h p hp]
  have h2 : l.filter (fun p => !decide (p.1 < k)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp; simp [h p hp]
  rw [h1, h2]

theorem alistSplitOff_all_ge {l : List (K × V)} {k : K}
    (h : ∀ p ∈ l, k ≤ p.1) : alistSplitOff l k = ([], l) := by
  unfold alistSplitOff
  have h1 : l.filter (fun p => decide (p.1 < k)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp [not_lt_of_le (h p hp)]
  have h2 : l.filter (fun p => !decide (p.1 < k)) = l := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp [not_lt_of_le (h p hp)]
  rw [h1, h2]

theorem alistRange_append (lo hi : Bound K) (l₁ l₂ : List (K × V)) :
    alistRange lo hi (l₁ ++ l₂) = alistRange lo hi l₁ ++ alistRange lo hi l₂ := by
  simp [alistRange, List.filter_append]

end AssocList

end BPlusTree
