module

public import ThreeGlobal.ExchangeComplexityTicketRun
public import ThreeGlobal.ExchangeComplexityScorePublic

/-! Preserve the pivot front end and every simplification with the compressed arm menus. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Packed

open ThreePlane.Exchange ThreePlane.Bridge ThreePlane.Exchange.Wreath ThreePlane.Frame ThreePlane.Duality

variable (kernel : Kernel)

def algorithm (k m : ℕ) (l : List (List ℕ)) : Answer :=
  Score.dispatch (fromPartitions kernel) k m l

theorem algorithm_eq_pivot (k m : ℕ) (l : List (List ℕ)) :
    algorithm kernel k m l = Pivot.algorithm k m l :=
  Score.dispatch_eq_pivot (fromPartitions_eq kernel) k m l

theorem algorithm_eq (k m : ℕ) (l : List (List ℕ)) :
    algorithm kernel k m l = classify k m l :=
  Score.dispatch_eq (fromPartitions_eq kernel) k m l

theorem positive (K : Type) [Field K] [CharZero K]
    (k m : ℕ) (l : List (List ℕ)) (d : ℕ) (xs : List (ℕ × ℕ)) :
    algorithm kernel k m l = .positive d xs ↔
      ValidInput k m l ∧ 0 < d ∧ genericDegree K (k+m) m (rows k l) = d ∧
      Tower (geometricAction K (k+m) m (rows k l)) xs ∧
      Tower (incidenceAction K (k+m) m (rows k l)) xs := by
  rw [algorithm_eq_pivot,Pivot.positive K]

/-- The original pair of cached operations is one admissible implementation. -/
def hybrid : Kernel where
  step := fun I => ⟨Fast.step I⟩
  degree := Product.Hybrid.degree
  step_eq := Fast.step_eq
  degree_eq _ := rfl

end ThreePlane.Compute.LR.Packed
