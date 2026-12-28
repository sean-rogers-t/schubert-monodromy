import ThreeGlobal.ExchangePartitionMethods

/-! Tests of the executable reference path, including the order of equal bins. -/
open ThreePlane.Compute ThreePlane.Exchange.Wreath ThreePlane.Exchange.Algorithm

#guard ThreePlane.Compute.classify 0 0 [] == .positive 1 []
#guard ThreePlane.Compute.classify 0 3 [[],[]] == .positive 1 []
#guard ThreePlane.Compute.classify 1 0 [[],[0]] == .positive 1 []
#guard ThreePlane.Compute.classify 1 2 [[1,0]] == .invalid (.height 0 2 1)
#guard ThreePlane.Compute.classify 2 2 [[3,1]] == .invalid (.width 0 0 3 2)
#guard ThreePlane.Compute.classify 2 2 [[0,2],[2]] == .invalid (.increase 0 0 1 0 2)
#guard ThreePlane.Compute.classify 2 2 [[2]] == .invalid (.area 2 4)

#guard decodePairs 0 (fun _ => 0) == none
#guard decodePairs 0 (fun _ => 1) == some []
#guard decodePairs 4 (fun b => [6,0,24,0,6][b]?.getD 0) == some [(4,2)]
#guard decodePairs 4 (fun b => [6,0,6,0,24][b]?.getD 0) == some [(2,1),(3,1)]
#guard decodeCounts [4,1,6] == some [(4,2),(2,1)]
#guard decodeCounts [1,8,2] == some [(2,1),(4,2)]
#guard pairValencies 6 (fun b => [9,0,27,0,27,0,18][b]?.getD 0) == [3,3,2]
#guard side 10 10 5 == 3
#guard side 10 5 10 == 2
#guard level 10 10 5 == (5,2)
#guard restore 5 2 [(5,1)] == [(5,2)]
#guard restore 3 1 [(2,1)] == [(3,1),(2,1)]

#guard Search.race (fun n : ℕ => n == 750000) (fun _ : ℕ => false)
  (Search.eventually (P := True) (iff_of_true ⟨750000,by decide⟩ trivial) (by simp))

#check ThreePlane.Compute.classify
#check classify_positive
#check byPackets_eq
#check shape_length
#print axioms classify_positive
#print axioms classify_empty
#print axioms classify_failure
#print axioms classify_unique
#print axioms byPackets_eq
#print axioms shape_length
#print axioms bounded_eq
#print axioms pairFormula_compact_length
#print axioms QF.quickSolve_eq
