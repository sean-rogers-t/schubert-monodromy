import ThreeGlobal.ExchangeLRAlgorithm

/-! Ordered-pair orbits using only LR support and a degree-one threshold. -/
namespace LROrbit

open ThreePlane.Compute.LR

private def matchesReport (k m : ℕ) (l : List (List ℕ)) (want : List ℕ) : Bool :=
  match Orbit.report k m l with
  | .ok xs => xs == want
  | .error _ => false

#guard matchesReport 0 0 [] [0]
#guard matchesReport 1 3 [[3]] [1]
#guard matchesReport 2 4 [[4],[2,2]] []
#guard matchesReport 2 6 [[6],[6]] [2]
#guard matchesReport 2 (2*10^120) (List.replicate 4 [10^120]) [0,2]
#guard matchesReport 7 2 (List.replicate 14 [1]) [5,7]
#guard matchesReport 3 3 (List.replicate 3 [2,1]) [0,3]

-- Four degree-six problems. The middle rank does not distinguish the two nested orders.
#guard matchesReport 4 4 [[1,1],[1,1],[3,2,1],[3,2,1]] [0,4]
#guard matchesReport 4 4 (List.replicate 4 [2,2]) [0,2,4]
#guard matchesReport 4 6 [[2,2,2],[1],[4],[2,2,2],[1],[4],[1],[1]] [0,2,4]
#guard matchesReport 4 6 [[1,1,1],[2],[5],[1,1,1],[2],[5],[2],[2]] [0,2,4]
#guard matchesReport 6 6 (List.replicate 4 [3,3,3]) [0,2,4,6]
#guard (Orbit.report 4 6 [[1]]).toOption.isNone

run_cmd Lean.logInfo "Matched LR orbital controls"

end LROrbit
