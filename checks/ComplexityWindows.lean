import ThreeGlobal.ExchangeComplexity

/-! Independent executable checks for the stronger optional test. -/

open ThreePlane.Compute ThreePlane.Compute.LR
open ThreePlane.Compute.LR.Separation

namespace CostWindowControls

private def rates : Prices := [(1,0),(1,1),(1,2),(2,1),(3,1),(1,4)]

private def allowed (l : List (List ℕ)) (t : Prices) (allRows : Bool) :=
  let p := rows 4 l
  (candidates t (if allRows then bestCuts p else []) p 4 l.length).sort (· ≤ ·)

private def rows14 := List.replicate 8 [1] ++ [[4],[4]]
private def rows19 := List.replicate 6 [1] ++ [[3],[3],[4]]
private def rows6 := List.replicate 4 [2,2]

#guard allowed rows14 [] false == [0,1,2]
#guard allowed rows14 [] true == [1,2]
#guard allowed rows19 rates false == [0,1]
#guard allowed rows6 rates true == [0,1,2] || allowed rows6 rates true == [0,2]
#guard strengthened 4 4 rows14 rates == .positive 14 [(14,1)]
#guard strengthened 4 4 rows19 rates == .positive 19 [(19,1)]
#guard strengthened 4 4 rows6 rates == .positive 6 [(4,2)]
#guard strengthened 2 2 [[2,2]] rates == .positive 1 []
#guard strengthened 3 3 [[3,3],[1,1,1]] rates == .zero

private def tall := List.replicate 2 [45,45,45,45] ++ List.replicate 87 [1] ++ [[2,2],[2,2]]

#guard validate 5 91 tall == none
#guard !Complexity.Screen.accepts 5 91 tall
#guard
  let p := rows 5 tall
  (floors p 91).length ≤ 5 && (remaining [(1,4)] p 91).sort (· ≤ ·) == [2] &&
    quick [(1,4)] p 91 == 1

#guard (greedy 3 {0,1,3,4,5,8,10}).sort (· ≤ ·) == [0,3,8]
#print axioms marks_force
#print axioms Saving.paid
#print axioms greedy_min
#print axioms orbit_cover
#print axioms cuts_complete
#print axioms trace_windows
#print axioms Complexity.Joint.charge_windows
#print axioms quick_eq
#print axioms level_windows
#print axioms strengthened_eq
run_cmd Lean.logInfo "Window controls passed"
end CostWindowControls
