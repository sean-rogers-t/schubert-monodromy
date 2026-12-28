import ThreeGlobal.ExchangeLRAlgorithm

/-! Exact answers in the interior and at both sides of the truncation wall. -/

namespace LRPivot

open ThreePlane.Compute.LR

#guard Pivot.choose [51,17,10,10,12,14] = .grouped
#guard Pivot.smallGaps [51,17,10,10,12,14] == []
#guard Pivot.solve [51,17,10,10,12,14] == 84
#guard Pivot.charge [51,17,10,10,12,14] == 5
#guard Pivot.smallGaps [7,2,3,3,5] == [2]
#guard Pivot.solve [7,2,3,3,5] == 9
#guard Pivot.solve [5,3,3,2,7,0,0] == 9
#guard Pivot.solve [0,0] == 1
#guard Pivot.solve [3,1,1,1] == 1
#guard Pivot.solve [5,1,1,1] == 0
#guard Pivot.solve [3,3,3] == 0
#guard Pivot.solve [3,3,3,3] == 4
#guard Pivot.choose [1001,1003,1005,1007,1009,1011,1013,1015] = .split
#guard Pivot.solve [1001,1003,1005,1007,1009,1011,1013,1015] == 348562975168054

private def wide := ((List.range 32).map (fun j => 10^160+1+j)) ++ [2,7,40]
private def gaps := (wide.sum-82) :: wide
#guard Pivot.smallGaps gaps == [2,7,40]
#guard Pivot.charge gaps == 210
#guard Pivot.algorithm 2 (wide.sum-41) (gaps.map (fun x => [x])) ==
  .positive 945145643202931377570 [(945145643202931377570,1)]
#guard Pivot.algorithm 2 11 [[8,1],[2],[3],[3],[5]] == .positive 9 [(9,1)]
#guard Pivot.algorithm 4 4 (List.replicate 4 [2,2]) == .positive 6 [(4,2)]
#guard Pivot.algorithm 4 2 (List.replicate 8 [1]) == .positive 14 [(14,1)]

run_cmd Lean.logInfo "Matched LR pivot controls"

end LRPivot
