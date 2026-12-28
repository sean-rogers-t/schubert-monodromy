import ThreeGlobal.ExchangePartitionMethods
import checks.PartitionConsumer

/- Independent specification, geometric degrees, and executable tests
of closed formulas and preprocessing. -/

namespace PartitionFour
open ThreePlane ThreePlane.Compute ThreePlane.Frame ThreePlane.Duality
open OrdinarySchubert.Partitions

theorem correct_raw : Correct byPartitions Answer.invalid Answer.zero Answer.positive := by
  rw [show byPartitions = Compute.classify from
    funext fun k => funext fun m => funext (byPartitions_eq k m)]
  exact correct

-- The input has weights 4,3,3,2, one inactive rectangle and an empty flag.
def p := [[5,1],[3],[3,0],[2],[2,2],[]]

set_option maxHeartbeats 900000

example (C : Type) [Field C] [CharZero C] :
    genericDegree C (2+9) 9 (rows 2 p) = 3 := by
  have h : classify 2 9 p = .positive 3 [(3,1)] := rowProbe_sound (by decide)
  exact ((classify_positive C ..).mp h).2.2.1

#guard rowProbe 2 9 p == some (.positive 3 [(3,1)])
#guard rowProbe 9 2 [[2,1,1,1,1],[1,1,1],[1,1,1],[1,1],[2,2],[]] ==
  some (.positive 3 [(3,1)])
#guard byPartitions 2 9 p == .positive 3 [(3,1)]
#guard byPartitions 2 2 [[1],[1],[1],[1]] == .positive 2 [(2,1)]
#guard byPartitions 2 6 [[5,1],[2,1],[1,1],[1]] == .zero
#guard byPartitions 2 6 [[4,1],[2,1],[2,1],[1]] == .positive 1 []
#guard byPartitions 2 7 [[4,4],[2,2],[1,1]] == .positive 1 []
#guard byPartitions 1 5 [[3],[1],[1],[]] == .positive 1 []
#guard byPartitions 2 1000000 (List.replicate 4 [500000]) ==
  .positive 500001 [(500001,1)]
#guard byPartitions 2 8 [[4,2],[3,1],[2],[2],[1,1]] == .positive 3 [(3,1)]
#guard rowProbe 2 3 (List.replicate 6 [1]) == none
#guard byPartitions 2 0 [[],[0,0]] == .positive 1 []
#guard byPartitions 2 2 [[1,0,0],[1],[1],[1]] == .invalid (.height 0 3 2)
#guard byPartitions 4 4 (List.replicate 4 [2,2]) == .positive 6 [(4,2)]
#guard byPartitions 5 4 [[3,3],[3],[1,1,1,1],[1,1,1],[1],[1],[1],[1]] ==
  .positive 4 [(2,1),(2,1)]
#guard byPartitions 4 3 [[1,1,1],[1,1,1],[2,2,2]] == .zero

#print axioms correct_raw
#print axioms Four.classify_rows_eq
#print axioms Four.classify_cols_eq
#print axioms Four.threshold
#print axioms Four.equal
#print axioms rowProbe_rows
#print axioms byPartitions_eq

end PartitionFour
