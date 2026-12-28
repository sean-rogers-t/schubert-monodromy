import ThreeGlobal.ExchangeLRCreateCostRun

namespace LRCreationGuards
open ThreePlane.Compute.LR.Product

private def checkProduct (k m : Nat) (xs : List (List Nat)) (z : List Nat)
    (c d cost : Nat) : Bool :=
  let ps := parts k m
  let lookup := fun a : List Nat => ps.find? fun p => key p == a
  match xs.mapM lookup, lookup z with
  | some l, some out =>
    Create.coefficient l out == c && Create.degree l == d &&
      Create.degreeWithCost l == (d,cost) && Create.degreeCharge (index k m) l == cost
  | _, _ => false

private def checkSigns (k m : Nat) (ys zs : List Nat) (n pos neg : Nat) : Bool :=
  let ps := parts k m
  let lookup := fun a : List Nat => ps.find? fun p => key p == a
  match lookup ys, lookup zs with
  | some y, some z =>
    let vs := Create.choices y
    vs.card == n && (vs.filter fun v => Create.term y z v = 1).card == pos &&
      (vs.filter fun v => Create.term y z v = -1).card == neg
  | _, _ => false

#guard checkProduct 0 7 [] [] 1 1 0
#guard checkProduct 0 7 [[], [], []] [] 1 1 0
#guard checkProduct 4 0 [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] [0, 0, 0, 0] 1 1 1
#guard checkProduct 1 7 [[3], [4]] [7] 1 1 0
#guard checkProduct 3 4 [] [0, 0, 0] 1 0 0
#guard checkProduct 3 4 [[2, 1, 0]] [2, 1, 0] 1 0 0
#guard checkProduct 3 4 [[0, 0, 0], [2, 1, 0], [0, 0, 0]] [2, 1, 0] 1 0 1
#guard checkProduct 2 3 [[3, 3]] [3, 3] 1 1 0
#guard checkProduct 2 3 [[1, 1], [1, 1], [1, 1]] [3, 3] 1 1 20
#guard checkProduct 3 3 [[2, 2, 0], [2, 2, 0], [1, 0, 0]] [3, 3, 3] 0 0 9
#guard checkProduct 3 3 [[3, 2, 1], [3, 2, 1], [3, 2, 1]] [3, 3, 3] 0 0 53
#guard checkProduct 3 3 [[2, 1, 0], [2, 1, 0], [2, 1, 0]] [3, 3, 3] 2 2 42
#guard checkProduct 3 4 [[2, 1, 0], [2, 1, 0]] [3, 2, 1] 2 0 0
#guard checkProduct 3 4 [[2, 1, 0], [2, 1, 0]] [3, 2, 0] 0 0 0
#guard checkProduct 3 4 [[2, 1, 0], [2, 1, 0], [2, 1, 0], [2, 1, 0]] [4, 4, 4] 8 8 144
#guard checkProduct 3 6 [[1, 0, 0], [3, 3, 2], [3, 3, 3]] [6, 6, 6] 1 1 64
#guard checkProduct 4 4 [[3, 2, 1, 0], [3, 2, 1, 0]] [4, 4, 3, 1] 3 0 0
#guard checkProduct 4 4 [[2, 1, 1, 0], [2, 1, 1, 0], [2, 1, 1, 0], [2, 1, 1, 0]] [4, 4, 4, 4] 9 9 828
#guard checkProduct 4 6 [[3, 2, 1, 0], [3, 2, 1, 0]] [5, 4, 2, 1] 4 0 0
#guard checkProduct 5 5 [[2, 2, 1, 0, 0], [2, 2, 1, 0, 0], [2, 2, 1, 0, 0], [2, 2, 1, 0, 0], [2, 2, 1, 0, 0]] [5, 5, 5, 5, 5] 235 235 9861
#guard checkProduct 5 5 [[2, 1, 1, 1, 0], [2, 1, 1, 1, 0], [2, 1, 1, 1, 0], [2, 1, 1, 1, 0], [2, 1, 1, 1, 0]] [5, 5, 5, 5, 5] 44 44 13414
#guard checkProduct 8 2 [[1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0]] [2, 2, 2, 2, 2, 2, 2, 2] 5 5 654
#guard checkProduct 8 3 [[1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1]] [3, 3, 3, 3, 3, 3, 3, 3] 1 1 41117
#guard checkProduct 9 2 [[1, 1, 1, 1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0, 0]] [2, 2, 2, 2, 2, 2, 2, 2, 2] 3 3 380
#guard checkProduct 12 1 [[1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 1 1 30
#guard checkSigns 0 7 [] [] 1 1 0
#guard checkSigns 2 2 [1, 1] [2, 1] 2 0 0
#guard checkSigns 2 2 [1, 1] [0, 0] 2 0 0
#guard checkSigns 2 2 [1, 1] [2, 0] 2 1 1
#guard checkSigns 3 3 [3, 2, 1] [3, 2, 1] 4 1 0
#guard checkSigns 3 3 [3, 2, 1] [3, 3, 0] 4 0 0
#guard checkSigns 4 4 [3, 3, 3, 0] [4, 3, 2, 0] 3 1 1
#guard checkSigns 4 7 [4, 3, 2, 1] [7, 2, 1, 0] 8 4 4
#guard checkSigns 6 6 [3, 3, 2, 2, 1, 1] [6, 2, 2, 1, 1, 0] 18 4 4

end LRCreationGuards
run_cmd Lean.logInfo "Matched LR creation controls"
