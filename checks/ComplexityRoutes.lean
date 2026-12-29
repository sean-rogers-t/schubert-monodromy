import ThreeGlobal.ExchangeComplexity

/-! Overlap the direct and shared solvers, including the actual general-rank core. -/

open ThreePlane.Compute ThreePlane.Compute.LR
namespace CostRouteControls
open ThreePlane.Compute.LR.Complexity.Joint

private def both (k m : ℕ) (l : List (List ℕ)) (want : Answer) : Bool :=
  Complexity.Screen.solve k m l == want && solve k m l == want && Packed.algorithm (kernel .shared) k m l == want &&
    Packed.algorithm (kernel .direct) k m l == want

private def cuts := [[4,2],[4,1],[2,1,1],[1,1,1],[1],[1]]

#guard both 4 5 cuts (.positive 6 [(3,1),(2,1)])
#guard both 4 4 [[1],[2,1],[2,1,1],[3,3,2]] (.positive 4 [(4,1)])
#guard both 3 3 [[3,3],[1,1,1]] .zero
#guard both 0 7 [[],[]] (.positive 1 [])
#guard both 5 4 [[4],[1,3]] (.invalid (.increase 1 0 1 1 3))
#guard both 2 (2*10^120) (List.replicate 4 [10^120]) (.positive (10^120+1) [(10^120+1,1)])
#guard Packed.fromPartitions (kernel .shared) 4 5 cuts == .positive 6 [(3,1),(2,1)]
#guard Packed.fromPartitions (kernel .direct) 4 5 cuts == .positive 6 [(3,1),(2,1)]
#guard choose 4 5 6 == Route.shared
#guard choose 4 50000 4 == Route.direct
#guard Fast.orbitHeight 12 == 94
#guard Complexity.Joint.exponent 12 == 187

run_cmd Lean.logInfo "Checked both cost routes"
end CostRouteControls
