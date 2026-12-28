import ThreeGlobal.ExchangeLRAnswer

/-!
Executable cross-checks. See checks/partition_fixtures.py for independent
tower computations including full recursive calls. Compare the signed
wide cases with checks/verify_lr_signed.py. These are interpreter tests.
-/

namespace LRExamples

open ThreePlane.Compute ThreePlane.Compute.LR

private def both (k m : ℕ) (l : List (List ℕ)) (d : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  let target := Answer.positive d xs
  algorithm k m l == target && Fast.fromPartitions k m l == target

-- Four different permutation actions of degree six.
#guard algorithm 2 10 (List.replicate 4 [5]) == .positive 6 [(6,1)]
#guard both 4 4 (List.replicate 4 [2,2]) 6 [(4,2)]
#guard both 4 6 [[2,2,2],[1],[4],[2,2,2],[1],[4],[1],[1]] 6 [(2,1),(3,1)]
#guard both 4 6 [[1,1,1],[2],[5],[1,1,1],[2],[5],[2],[2]] 6 [(3,1),(2,1)]

-- A decreasing quotient arm and a step which has to use the upper face.
#guard both 4 5 [[4,2],[4,1],[2,1,1],[1,1,1],[1],[1]] 6 [(3,1),(2,1)]
#guard both 6 4 (List.replicate 4 [2,2,2]) 10 [(5,2)]

-- Omitting the right support would give the wrong first meeting center.
#guard both 4 4 [[1],[2,1],[2,1,1],[3,3,2]] 4 [(4,1)]
#guard both 4 4 (List.replicate 16 [1]) 24024 [(24024,1)]

-- Require genuine recursion through a nontrivial smaller action.
private def block := [[2,2],[2,2],[5],[1,1,1,1,1]]
#guard both 6 6 (block ++ block) 12 [(4,2),(2,1)]
#guard both 6 6 (List.replicate 4 [1] ++ List.replicate 2 [4,4] ++
  List.replicate 2 [2,2,2,2]) 12 [(2,1),(4,2)]
#guard both 6 6 (List.replicate 4 [3,3,3,0]) 20 [(6,3)]

#guard algorithm 3 3 [[3,3],[1,1,1]] == .zero
#guard algorithm 0 7 [[],[]] == .positive 1 []
#guard algorithm 4 0 [[],[0,0,0]] == .positive 1 []
#guard algorithm 4 5 [[3,2,1,0,0]] == .invalid (.height 0 5 4)
#guard algorithm 5 4 [[4],[1,3]] == .invalid (.increase 1 0 1 1 3)

-- Width is much larger than the work in the signed branch.
private def wide := [[1000000000001,1],[700000000002,2],[2000000000003,3],
  [1000000000004,4],[700000000005,5]]
#guard Signed.work (rowWeights wide) == 18
#guard algorithm 2 2700000000015 wide == Pieri.single 245000000001050000000001
#guard algorithm 2 10500000000015 [[1000000000007],[2000000000002],[3000000000005],
  [4000000000004],[5000000000009],[6000000000003]] ==
    Pieri.single 5437500000063875000000165500000000000
#guard Signed.adaptive [5*10^12,10^12,10^12,10^12,10^12] == 0
#guard Signed.adaptive [4*10^12,10^12,10^12,10^12,10^12] == 1
#guard Signed.adaptive [0,3,4,0] == 0
#guard Signed.adaptive [] == 1

run_cmd Lean.logInfo "Matched LR action and wide-input controls"

end LRExamples
