module

public import ThreeGlobal.ExchangeLRJump
public import ThreeGlobal.ExchangeLRPathSolver
public import ThreeGlobal.ExchangeLRPathCost

/-! Unconditional two-row and two-column Littlewood–Richardson monodromy algorithm. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR

open ThreePlane.Frame ThreePlane.Duality

open ThreePlane.Bridge ThreePlane.Exchange.Wreath
variable {ι : Type} [Fintype ι] {k m n t : ℕ} {p : ι → Fin 2 → ℕ}
  {l : List (List ℕ)} (K : Type) [Field K] [CharZero K]

/-- The actual geometric degree counts chains of skew fillings of
the rectangle, with the original two-part contents, in any order. -/
theorem tableaux (s : Shape p n m) (e : Fin t ≃ ι) :
    genericDegree K n m p = Nat.card (Chain m 0 0 (contents p e)) :=
  degree_eq_card_chain jump K s e

theorem scan_degree (s : Shape p n m) (e : Fin t ≃ ι) :
    fastCount (List.ofFn fun i => Pieri.weight p (e i)) = genericDegree K n m p :=
  (fastCount_eq _).trans (degree K s e).symm

/-- When the count is bigger than one the two actions are full symmetric
in their natural action, encoded by the singleton level (d,1). -/
theorem scan_actions (s : Shape p n m) (e : Fin t ≃ ι) {d : ℕ}
    (h : fastCount (List.ofFn fun i => Pieri.weight p (e i)) = d) (many : 1 < d) :
    Tower (geometricAction K n m p) [(d,1)] ∧ Tower (incidenceAction K n m p) [(d,1)] := by
  rw [scan_degree K s e] at h
  subst d
  exact Pieri.level s (.inl (by omega)) many

theorem rows_correct (m : ℕ) (l : List (List ℕ)) :
    solveRows m l = classify 2 m l := solveRows_eq jump ..

theorem columns_correct (k : ℕ) (l : List (List ℕ)) :
    solveCols k l = classify k 2 l := solveCols_eq jump ..

theorem rows_answer (v : ValidInput 2 m l) :
    byPartitions 2 m l = Pieri.single (fastCount (rowWeights l)) := by
  rw [byPartitions_eq jump, classify_rows_eq jump v,fastCount_eq]

theorem columns_answer (v : ValidInput k 2 l) :
    byPartitions k 2 l = Pieri.single (fastCount (colWeights l)) := by
  rw [byPartitions_eq jump, classify_cols_eq jump v,fastCount_eq]

theorem correct (k m : ℕ) (l : List (List ℕ)) :
    byPartitions k m l = classify k m l := byPartitions_eq jump ..

theorem positive (k m d : ℕ) (l : List (List ℕ)) (xs : List (ℕ × ℕ)) :
    byPartitions k m l = .positive d xs ↔
      ValidInput k m l ∧ 0 < d ∧ genericDegree K (k+m) m (rows k l) = d ∧
      Tower (geometricAction K (k+m) m (rows k l)) xs ∧
      Tower (incidenceAction K (k+m) m (rows k l)) xs := by
  rw [correct, classify_positive K]

theorem empty (k m : ℕ) (l : List (List ℕ)) :
    byPartitions k m l = .zero ↔
      ValidInput k m l ∧ genericDegree K (k+m) m (rows k l) = 0 := by
  rw [correct, classify_zero K]

theorem invalid (k m : ℕ) (l : List (List ℕ)) (e : InputError) :
    byPartitions k m l = .invalid e ↔ validate k m l = some e := by
  rw [correct, classify_invalid]

end ThreePlane.Compute.LR
