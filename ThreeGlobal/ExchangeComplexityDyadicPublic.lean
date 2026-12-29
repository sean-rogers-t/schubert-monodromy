module

public import ThreeGlobal.ExchangeComplexityDyadicRun
public import ThreeGlobal.ExchangeComplexityScorePublic

/-! The public algorithm with a sparse strip option at every general-rank call. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Score.Dyadic

open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension
open ThreePlane.Bridge ThreePlane.Exchange.Wreath ThreePlane.Frame ThreePlane.Duality

def algorithm (k m : ℕ) (l : Partitions) : Answer := Score.dispatch fromPartitions k m l

theorem algorithm_eq_pivot (k m : ℕ) (l : Partitions) :
    algorithm k m l = Pivot.algorithm k m l :=
  Score.dispatch_eq_pivot fromPartitions_eq k m l

theorem algorithm_eq (k m : ℕ) (l : Partitions) :
    algorithm k m l = classify k m l :=
  Score.dispatch_eq fromPartitions_eq k m l

theorem positive (K : Type) [Field K] [CharZero K]
    (k m : ℕ) (l : List (List ℕ)) (d : ℕ) (xs : List (ℕ × ℕ)) :
    algorithm k m l = .positive d xs ↔
      ValidInput k m l ∧ 0 < d ∧ genericDegree K (k+m) m (rows k l) = d ∧
      Tower (geometricAction K (k+m) m (rows k l)) xs ∧
      Tower (incidenceAction K (k+m) m (rows k l)) xs := by
  rw [algorithm_eq_pivot,Pivot.positive K]

end ThreePlane.Compute.LR.Score.Dyadic
