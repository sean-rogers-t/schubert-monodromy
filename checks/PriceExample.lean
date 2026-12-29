import ThreeGlobal.ExchangeComplexity

/-! The complete price list can strictly improve the six-rate list after all mark floors. -/
open ThreePlane.Compute ThreePlane.Compute.LR ThreePlane.Compute.LR.Separation
namespace PriceSample

private def labels : List (List ℕ) := [[5],[5],[4,4]] ++ List.replicate 6 [1]
private def sample : Prices := [(1,0),(1,1),(1,2),(2,1),(3,1),(1,4)]
private def before := rows 4 labels

#guard validate 4 6 labels == none
#guard (remaining sample before 6).sort (· ≤ ·) == [0,1,2]
#guard quick sample before 6 == 2
#guard (remaining ((2,3)::sample) before 6).sort (· ≤ ·) == [0,1]
#guard quick ((2,3)::sample) before 6 == 1
#guard (remaining ((3,2)::(2,3)::sample) before 6).sort (· ≤ ·) == [0]
#guard strengthened 4 6 labels ((2,3)::sample) == .positive 60 [(60,1)]
run_cmd Lean.logInfo "4 by 6, degree 60, one interval at 3/2"
end PriceSample
