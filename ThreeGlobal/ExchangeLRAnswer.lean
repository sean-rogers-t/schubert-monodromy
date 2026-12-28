module

public import ThreeGlobal.ExchangeLRDispatch

/-! What the algorithm computes on the two permutation actions, including all error cases. -/

@[expose] public section
namespace ThreePlane.Compute.LR

open ThreePlane.Frame ThreePlane.Duality ThreePlane.Bridge ThreePlane.Exchange.Wreath

variable {k m d : ℕ} {l : List (List ℕ)} {xs : List (ℕ × ℕ)}
    (K : Type) [Field K] [CharZero K]

theorem algorithm_positive (k m : ℕ) (l : List (List ℕ)) (d : ℕ) (xs : List (ℕ × ℕ)) :
    algorithm k m l = .positive d xs ↔
      ValidInput k m l ∧ 0 < d ∧ genericDegree K (k+m) m (rows k l) = d ∧
      Tower (geometricAction K (k+m) m (rows k l)) xs ∧
      Tower (incidenceAction K (k+m) m (rows k l)) xs := by
  rw [algorithm_eq,classify_positive K]

theorem algorithm_unique {d : ℕ} {xs : List (ℕ × ℕ)}
    (h : algorithm k m l = .positive d xs) (ys : List (ℕ × ℕ)) :
    (Tower (geometricAction K (k+m) m (rows k l)) ys ↔ ys = xs) ∧
    (Tower (incidenceAction K (k+m) m (rows k l)) ys ↔ ys = xs) := by
  rw [algorithm_eq] at h
  exact classify_unique K h ys

theorem algorithm_zero (k m : ℕ) (l : List (List ℕ)) :
    algorithm k m l = .zero ↔
      ValidInput k m l ∧ genericDegree K (k+m) m (rows k l) = 0 := by
  rw [algorithm_eq,classify_zero K]

theorem algorithm_one (k m : ℕ) (l : List (List ℕ)) :
    algorithm k m l = .positive 1 [] ↔
      ValidInput k m l ∧ genericDegree K (k+m) m (rows k l) = 1 := by
  rw [algorithm_eq,classify_one K]

theorem algorithm_invalid (k m : ℕ) (l : List (List ℕ)) (e : InputError) :
    algorithm k m l = .invalid e ↔ validate k m l = some e := by
  rw [algorithm_eq,classify_invalid]

theorem algorithm_parameters {d : ℕ} {xs : List (ℕ × ℕ)}
    (h : algorithm k m l = .positive d xs) :
    d = (xs.map fun a => a.1.choose a.2).prod ∧
    ∀ a ∈ xs, 1 ≤ a.2 ∧ 2*a.2 ≤ a.1 := by
  rw [algorithm_eq] at h
  exact classify_parameters h

theorem algorithm_rows (v : ValidInput 2 m l) :
    algorithm 2 m l = Pieri.single (Plan.solve (rowWeights l)) := by
  rw [algorithm_eq,Plan.solve_eq,classify_rows_eq jump v]

theorem algorithm_columns (v : ValidInput k 2 l) :
    algorithm k 2 l = Pieri.single (Plan.solve (colWeights l)) := by
  rw [algorithm_eq,Plan.solve_eq,classify_cols_eq jump v]

theorem algorithm_dp (k m : ℕ) (l : List (List ℕ)) :
    algorithm k m l = DP.fromPartitions k m l := by rw [algorithm_eq,DP.fromPartitions_eq]

theorem algorithm_fast (k m : ℕ) (l : List (List ℕ)) :
    algorithm k m l = Fast.fromPartitions k m l := by rw [algorithm_eq,Fast.fromPartitions_eq]

theorem algorithm_degree :
    Product.fromPartitions k m l = .ok d ↔
      (d = 0 ∧ algorithm k m l = .zero) ∨ ∃ ys, algorithm k m l = .positive d ys := by
  rw [Product.fromPartitions_iff ℚ]
  constructor
  · rintro ⟨v,deg⟩
    cases h : algorithm k m l with
    | invalid e => exact ((validate_error ((algorithm_invalid ..).mp h)).2 v).elim
    | zero => exact .inl ⟨deg.symm.trans ((algorithm_zero ℚ ..).mp h).2,rfl⟩
    | positive d' ys =>
      have he := deg.symm.trans ((algorithm_positive ℚ ..).mp h).2.2.1
      exact .inr ⟨ys,by rw [he]⟩
  rintro (⟨rfl,h⟩|⟨ys,h⟩)
  · exact (algorithm_zero ℚ ..).mp h
  have t := (algorithm_positive ℚ ..).mp h
  exact ⟨t.1,t.2.2.1⟩

end ThreePlane.Compute.LR
