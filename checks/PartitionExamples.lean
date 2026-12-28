import ThreeGlobal.ExchangePartitionMethods

/- Execute on raw input. All the shortcuts used here have equality theorems
on arbitrary inputs. The guards are regression tests outside the proofs. -/

open ThreePlane.Compute ThreePlane.Exchange.Wreath
open ThreePlane.Exchange.Algorithm ThreePlane.Exchange.Algorithm.Extension

namespace PartitionExamples

#guard accelerated 2 2 [[1,0,0],[1],[1],[1]] == .invalid (.height 0 3 2)
#guard accelerated 2 2 [[2],[1,1]] == .zero
#guard accelerated 2 2 [[1,1],[],[1,1]] == .positive 1 []
#guard accelerated 2 3 [[3],[1,1],[1]] == .zero
#guard accelerated 0 0 [[],[]] == .positive 1 []
#guard accelerated 3 0 [[0],[],[0]] == .positive 1 []

def testAnswer (k m : ℕ) (l : Partitions) (d : ℕ) (xs : Levels)
    (counts : List ℕ) (order : ℕ) : Bool :=
  let A := accelerated k m l
  A == .positive d xs && statistics A == some (d,counts,order)

#guard testAnswer 4 4 (List.replicate 4 [2,2]) 6 [(4,2)] [4,1] 24
#guard testAnswer 4 6 [[2,2,2],[1],[4],[2,2,2],[1],[4],[1],[1]]
  6 [(2,1),(3,1)] [1,4] 48
#guard testAnswer 4 6 [[1,1,1],[2],[5],[1,1,1],[2],[5],[2],[2]]
  6 [(3,1),(2,1)] [2,3] 72
#guard testAnswer 6 4 (List.replicate 4 [2,2,2]) 10 [(5,2)] [6,3] 120
#guard testAnswer 6 6 [[2,2],[2,2],[5],[1,1,1,1,1],[2,2],[2,2],[5],[1,1,1,1,1]]
  12 [(4,2),(2,1)] [4,1,6] 1152
#guard testAnswer 6 6 [[1],[1],[1],[1],[4,4],[4,4],[2,2,2,2],[2,2,2,2]]
  12 [(2,1),(4,2)] [1,8,2] 1536
#guard testAnswer 6 6 (List.replicate 4 [3,3,3,0]) 20 [(6,3)] [9,9,1] 720
#guard let t := encode [(19,9),(21,10),(18,5),(2,1),(3,1),(2,1)]
       accelerated t.1 t.2.1 t.2.2 ==
         .positive 3350074152192768 [(19,9),(21,10),(18,5),(2,1),(3,1),(2,1)]
#guard match orient 10 10 5 with | .lower => false | .upper => true
#guard match orient 6 4 4 with | .lower => true | .upper => false

#print axioms accelerated_eq
#print axioms statistics_correct
#print axioms encode_fast
#print axioms Built.accelerates
#print axioms oppositeProbe_sound
#print axioms Row.DegreeProof.histogram_eq
#print axioms Row.degree_complete
#print axioms Row.fromDegree_eq
#print axioms Code.inspect_point
#print axioms Code.meet_iff

end PartitionExamples
