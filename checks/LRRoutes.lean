import ThreeGlobal.ExchangeLRAlgorithm

/-! Controls for route selection and the counted evaluators. -/
namespace LRRoutes

open ThreePlane.Compute ThreePlane.Compute.LR

#guard Plan.route [1,1,1,1] = .scan
#guard Plan.route (List.replicate 4 (10^120)) = .grouped
#guard Plan.route [1001,1003,1005,1007,1009,1011,1013,1015] = .split

-- Order of tests matters for the cost of an input in the overlap.
#guard Plan.charge (rowWeights [[2],[2]]) == 5
#guard Plan.charge ((colWeights [[2],[2]]).filter (0 < ·)) == 0
#guard algorithm 2 2 [[2],[2]] == .positive 1 []
#guard algorithm 2 4 [[4],[2,2]] == .zero
#guard algorithm 2 (2*10^120) (List.replicate 4 [10^120]) ==
  .positive (10^120+1) [(10^120+1,1)]

open ThreePlane.Compute.LR.Product

private def routed (k m : ℕ) (u : List ℕ) (p : Bool) : Bool :=
  let ps := parts k m
  match ps.find? (fun x => key x == u) with
  | none => false
  | some y =>
    let I := index k m
    let l := [y,y,y,y]
    let run := Hybrid.degreeWithCost l
    decide (Hybrid.prefer y) == p &&
    run.1 == degree l && run.1 == Hybrid.degree l &&
    run.2 == Hybrid.degreeAdditions l &&
    run.2 ≤ 2 * Hybrid.budget k m &&
    ps.all fun x =>
      let v := Hybrid.transitionWithCost I x y
      v.2 == Hybrid.transitionAdditions x y &&
      v.2 ≤ Hybrid.budget k m &&
      v.1.map key == (transitionAt I x y).map key

#guard routed 2 4 [2,0] true
#guard routed 3 3 [2,1,1] true
#guard routed 4 2 [1,1,1,1] false
#guard routed 4 3 [2,1,0,0] true
#guard routed 4 3 [2,1,1,1] false

run_cmd Lean.logInfo "Matched LR routing controls"

end LRRoutes
