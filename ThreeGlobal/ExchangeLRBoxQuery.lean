module

public import ThreeGlobal.ExchangeLRProductTransition

/-!
# Interlacing sums from a partition zeta table

Impose each positive lower bound by subtracting a smaller upper box.
Clipping the entire suffix keeps every lookup key a partition. On
weakly decreasing inputs this has the same effect as clipping just
the selected coordinate. When several consecutive lower bounds agree,
the last one implies all the earlier ones.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Range

variable {k m : ℕ}

/-- The lower bound on row `r` of a partition interlacing `z`. -/
def lowerAt (z : Part k m) (r : ℕ) : ℕ :=
  if h : r+1 < k then get z ⟨r+1,h⟩ else 0

/-- Keep the last occurrence of each distinct positive lower bound. -/
def queryRows (z : Part k m) : List (Fin k) :=
  (List.finRange k).filter fun i => lowerAt z (i.val+1) < lowerAt z i.val

theorem mem_queryRows (z : Part k m) (i : Fin k) :
    i ∈ queryRows z ↔ lowerAt z (i.val+1) < lowerAt z i.val := by
  simp [queryRows]

theorem queryRows_pos {z : Part k m} {i : Fin k} (hi : i ∈ queryRows z) :
    0 < lowerAt z i.val :=
  Nat.zero_lt_of_lt ((mem_queryRows z i).mp hi)

private theorem all_lowers (x z : Part k m)
    (h : ∀ i ∈ queryRows z, lowerAt z i.val ≤ get x i) (i : Fin k) :
    lowerAt z i.val ≤ get x i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.reverseInduction with
    | last => simp [lowerAt]
    | cast j ih =>
      by_cases d : lowerAt z (j.val+1) < lowerAt z j.val
      · exact h j.castSucc ((mem_queryRows ..).mpr d)
      exact (le_of_not_gt d).trans (ih.trans (mono x (Fin.castSucc_lt_succ.le)))

/-- Apply one additional coordinate cap to a partition upper bound. -/
def clipUpper (t : Part k m) (i : Fin k) (a : ℕ) : Part k m :=
  ofRows (fun j => if i ≤ j then min (get t j) a else get t j)
    (by
      intro j r h
      have := mono t h
      dsimp only
      split_ifs <;> omega)
    (by intro j; have := bound t j; split <;> omega)

theorem clipUpper_iff (x t : Part k m) (i : Fin k) (a : ℕ) :
    (∀ j, get x j ≤ get (clipUpper t i a) j) ↔
      (∀ j, get x j ≤ get t j) ∧ get x i ≤ a := by
  rw [clipUpper,get_ofRows]
  constructor
  · intro h
    refine ⟨fun j => ?_,?_⟩
    · have := h j
      split at this <;> omega
    have := h i
    rw [ite_eq_left le_rfl] at this
    exact this.trans (min_le_right ..)
  rintro ⟨h,e⟩ j
  split
  next hi => exact le_min (h j) ((mono x hi).trans e)
  exact h j

/-- The ordinary upper box, intersected with the listed lower bounds. -/
abbrev inBox (z : Part k m) (rows : List (Fin k)) (t x : Part k m) : Prop :=
  (∀ j, get x j ≤ get t j) ∧ ∀ i ∈ rows, lowerAt z i.val ≤ get x i

theorem inBox_iff (x z : Part k m) : inBox z (queryRows z) z x ↔ across x z := by
  constructor
  · rintro ⟨upper,lower⟩
    refine ⟨upper,fun i hi => ?_⟩
    have p := all_lowers x z lower i
    rw [lowerAt,dite_eq_left hi] at p
    exact p
  rintro ⟨upper,lower⟩
  refine ⟨upper,fun i _ => ?_⟩
  rw [lowerAt]
  split
  · exact lower i _
  exact Nat.zero_le _

/-- Both the evaluator and its instrumented version use this traversal. -/
def differences {α : Type} (read : Part k m → α) (subtract : α → α → α)
    (z : Part k m) : List (Fin k) → Part k m → α
  | [], t => read t
  | i :: rows, t =>
    subtract (differences read subtract z rows t)
      (differences read subtract z rows (clipUpper t i (lowerAt z i.val - 1)))

/-- Evaluate the interlacing sum by looking up cumulative coefficients. -/
def query (v : Vector) (z : Part k m) : ℕ :=
  differences (atPart v) Nat.sub z (queryRows z) z

/-- The clipped box is exactly the part failing the new lower bound.
The two summands are disjoint, so each natural subtraction is exact. -/
theorem split_box (f : Part k m → ℕ) (z t : Part k m) (rows : List (Fin k))
    (i : Fin k) (pos : 0 < lowerAt z i.val) :
    (∑ x : Part k m, if inBox z rows t x then f x else 0) =
      (∑ x : Part k m, if inBox z (i::rows) t x then f x else 0) +
      ∑ x : Part k m, if inBox z rows (clipUpper t i (lowerAt z i.val-1)) x then f x else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have keep : inBox z (i::rows) t x ↔ inBox z rows t x ∧ lowerAt z i.val ≤ get x i := by
    simp [inBox,and_left_comm,and_comm]
  have drop : inBox z rows (clipUpper t i (lowerAt z i.val-1)) x ↔
      inBox z rows t x ∧ ¬ lowerAt z i.val ≤ get x i := by
    rw [inBox,clipUpper_iff,inBox,show get x i ≤ lowerAt z i.val-1 ↔
      ¬ lowerAt z i.val ≤ get x i by omega]
    exact and_right_comm
  by_cases ok : lowerAt z i.val ≤ get x i <;> simp [keep,drop,ok]

theorem differences_eq (v : Vector) (f : Part k m → ℕ)
    (good : ∀ t : Part k m, atPart v t = ∑ x : Part k m,
      if (∀ i, get x i ≤ get t i) then f x else 0)
    (z : Part k m) (rows : List (Fin k)) (t : Part k m)
    (pos : ∀ i ∈ rows, 0 < lowerAt z i.val) :
    differences (atPart v) Nat.sub z rows t =
      ∑ x : Part k m, if inBox z rows t x then f x else 0 := by
  induction rows generalizing t with
  | nil => simp [differences,good,inBox]
  | cons i rows ih =>
    have p : ∀ j ∈ rows, 0 < lowerAt z j.val := fun j hj => pos j (List.mem_cons_of_mem _ hj)
    rw [differences,ih t p,ih _ p,split_box f z t rows i (pos i (List.mem_cons_self ..))]
    exact Nat.add_sub_cancel _ _

theorem query_eq (v : Vector) (f : Part k m → ℕ)
    (good : ∀ t : Part k m, atPart v t = ∑ x : Part k m,
      if (∀ i, get x i ≤ get t i) then f x else 0) (z : Part k m) :
    query v z = ∑ x : Part k m, if across x z then f x else 0 := by
  rw [query,differences_eq v f good z _ z (fun _ hi => queryRows_pos hi)]
  simp only [inBox_iff]

end ThreePlane.Compute.LR.Product.Range
