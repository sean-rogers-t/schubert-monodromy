module

public import ThreeGlobal.ExchangeLRProductInput
public import ThreeGlobal.ExchangeLRProductCost
public import ThreeGlobal.ExchangeLR

/-!
# Unconditional correctness of the finite product table

The factorization used by triangular elimination is now supplied by
the geometric theorem. In two rows there are independent comparisons
both to chains of skew fillings and to the sliding-window computation.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

open ThreePlane.Frame ThreePlane.Duality

variable {k n m t : ℕ} {ι : Type} [Fintype ι] {p : ι → Fin k → ℕ}
    {l : List (List ℕ)}

theorem table_correct (xs : List (Part k m)) : Correct (run xs) xs :=
  run_correct (Slice.factor k m) xs

theorem coefficient_correct (xs : List (Part k m)) (z : Part k m) :
    coefficient xs z = top (dual z :: xs) :=
  coefficient_eq (Slice.factor k m) xs z

theorem coefficient_perm {xs ys : List (Part k m)} (h : xs.Perm ys) (z : Part k m) :
    coefficient xs z = coefficient ys z := by
  rw [coefficient_correct,coefficient_correct,top_perm (.cons _ h)]

theorem degree_correct (xs : List (Part k m)) : degree xs = top xs :=
  degree_eq (Slice.factor k m) xs

theorem degree_perm {xs ys : List (Part k m)} (h : xs.Perm ys) :
    degree xs = degree ys := by rw [degree_correct,degree_correct,top_perm h]

/-- Arbitrary rank, arbitrary order of labels, over every field of characteristic zero. -/
theorem generic_degree (K : Type) [Field K] [CharZero K] (s : Shape p n m) (e : Fin t ≃ ι) :
    genericDegree K n m p = degree (ofShape s e) :=
  degree_of_shape (Slice.factor k m) K s e

theorem fromPartitions_correct (K : Type) [Field K] [CharZero K] (h : ValidInput k m l) :
    fromPartitions k m l = .ok (genericDegree K (k+m) m (rows k l)) :=
  fromPartitions_valid (Slice.factor k m) K h

theorem fromPartitions_iff (K : Type) [Field K] [CharZero K] {d : ℕ} :
    fromPartitions k m l = .ok d ↔
      ValidInput k m l ∧ genericDegree K (k+m) m (rows k l) = d := by
  by_cases v : ValidInput k m l
  · rw [fromPartitions_correct K v, Except.ok.injEq, and_iff_right v]
  obtain ⟨e,h⟩ := Option.ne_none_iff_exists'.mp (mt (validate_iff_validInput k m l).mp v)
  rw [fromPartitions_error.mpr h]
  simp [v]

variable {q : ι → Fin 2 → ℕ}

theorem degree_eq_chain (s : Shape q n m) (e : Fin t ≃ ι) :
    degree (ofShape s e) = Nat.card (Chain m 0 0 (contents q e)) :=
  (generic_degree ℚ s e).symm.trans (LR.tableaux ℚ s e)

theorem degree_eq_scan (s : Shape q n m) (e : Fin t ≃ ι) :
    degree (ofShape s e) = fastCount (List.ofFn fun i => Pieri.weight q (e i)) :=
  (generic_degree ℚ s e).symm.trans (LR.scan_degree ℚ s e).symm

theorem two_rows (v : ValidInput 2 m l) :
    fromPartitions 2 m l = .ok (fastCount (rowWeights l)) := by
  rw [fromPartitions_correct ℚ v, rowWeights_eq]
  exact congrArg Except.ok (LR.scan_degree ℚ ((validInput_iff ..).mp v).2 (Equiv.refl _)).symm

theorem two_columns (v : ValidInput k 2 l) :
    fromPartitions k 2 l = .ok (fastCount (colWeights l)) := by
  have s := ((validInput_iff ..).mp v).2
  rw [fromPartitions_correct ℚ v, colWeights_eq v, genericDegree,
    dual_degree ℚ s.size s.rows s.bound]
  exact congrArg Except.ok (LR.scan_degree ℚ (transpose_shape s) (Equiv.refl _)).symm

end ThreePlane.Compute.LR.Product
