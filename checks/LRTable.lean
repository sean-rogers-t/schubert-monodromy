module

meta import ThreeGlobal.ExchangeLRProductTransition
meta import ThreeGlobal.ExchangeLRProductCertificate
meta import ThreeGlobal.ExchangeLRChoices
import ThreeGlobal.ExchangeLRProductTransition
import ThreeGlobal.ExchangeLRProductCertificate
import ThreeGlobal.ExchangeLRChoices

/-!
# Regression controls for the finite LR product

These guards exercise the compiled programs independently of the
correctness statements, including intermediate grades and invalid labels.
-/

namespace LRTable

open ThreePlane.Compute ThreePlane.Compute.LR.Product

private def result (k m : ℕ) (l : List (List ℕ)) :
    Sum InputError ℕ :=
  match fromPartitions k m l with
  | .error e => .inl e
  | .ok d => .inr d

#guard result 0 0 [] == .inr 1
#guard result 0 7 [[],[]] == .inr 1
#guard result 4 0 [[0],[],[0,0,0]] == .inr 1
#guard result 3 3 [[3,3],[1,1,1]] == .inr 0
#guard result 3 3 [[2,1],[],[2,1,0],[2,1]] == .inr 2
#guard result 3 4 (List.replicate 4 [2,1]) == .inr 8
#guard result 3 4 [[3,1],[2,1],[2,1],[1,1]] == .inr 4
#guard result 4 4 (List.replicate 16 [1]) == .inr 24024
#guard result 4 4 (List.replicate 4 [2,2]) == .inr 6
#guard result 4 4 (List.replicate 4 [3,1]) == .inr 9
#guard result 5 5 (List.replicate 5 [3,2]) == .inr 235

#guard result 2 4 [[1],[4,0,0]] == .inl (.height 1 3 2)
#guard result 3 4 [[1],[2,5]] == .inl (.increase 1 0 1 2 5)
#guard result 3 4 [[1],[5]] == .inl (.width 1 0 5 4)
#guard result 3 4 [[1],[2]] == .inl (.area 3 12)

#guard result 2 4 (List.replicate 8 [1]) == .inr (LR.fastCount (List.replicate 8 1))
#guard result 4 2 (List.replicate 8 [1]) == .inr (LR.fastCount (List.replicate 8 1))

private def hook : Part 3 4 := ofRows ![2,1,0]
  (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  (by intro i; fin_cases i <;> decide)

-- All five terms of the square in a box of height three and width four.
private def square : List (List ℕ × ℕ) :=
  let v := run [hook,hook]
  (parts 3 4).filterMap fun z =>
    let c := atPart v.data z
    if c = 0 then none else some (key z,c)

#guard square == [([4,2,0],1),([3,3,0],1),([4,1,1],1),([3,2,1],2),([2,2,2],1)]
#guard coefficient [hook,hook] hook == 0
#guard (parts 4 6).length == 210

#print axioms ThreePlane.Compute.Opposite.triple
#print axioms ThreePlane.Compute.LR.Slice.factor
#print axioms parts_length
#print axioms slots_le
#print axioms degreeAdditions_le
#print axioms coefficient_le
#print axioms coefficient_correct
#print axioms degree_correct
#print axioms generic_degree
#print axioms fromPartitions_iff
#print axioms degree_eq_chain
#print axioms ThreePlane.Compute.LR.Product.two_rows
#print axioms two_columns

-- All five outputs of the hook square. The following controls also
-- exercise the empty, full, overflow and interlacing branches.
#guard (transition hook hook).map key == square.map Prod.fst
#guard (transitionAt (index 3 4) hook hook).map key == square.map Prod.fst
#guard (transition hook (dual hook)).map key == [[4,4,4]]
#guard (transition (rectangle 3 4) hook).isEmpty
#guard (transition (emptyPart 30 30) (rectangle 30 30)).length == 1

private def oneBox : Part 3 4 := ofRows ![1,0,0]
  (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  (by intro i; fin_cases i <;> decide)

#guard (transition hook oneBox).map key == [[3,1,0],[2,2,0],[2,1,1]]
#guard (transition oneBox hook).map key == [[3,1,0],[2,2,0],[2,1,1]]

open ThreePlane.Compute.LR

#guard Certificate.quick 3 4 (List.replicate 4 [2,1]) == some (.positive 8 [(8,1)])
#guard Certificate.quick 4 4 (List.replicate 4 [2,2]) == none
#guard Certificate.probe 3 3 (List.replicate 3 [2,1]) == some (.positive 2 [(2,1)])
#guard Certificate.probe 3 3 [[1,2],[3],[3]] == some (.invalid (.increase 0 0 1 1 2))
#guard Certificate.fromCenters 4 4 4 6 [0,2,4] == none
#guard Certificate.fromCenters 4 4 4 9 [0,4] == some (.positive 9 [(9,1)])
#guard Certificate.fromCenters 6 6 4 35 [0,2,4,6] == some (.positive 35 [(7,3)])
#guard Certificate.byRank 462 5 == some (.positive 462 [(11,5)])
#guard Certificate.byRank 8 2 == none
#guard Certificate.byRank (2^30) 30 == some (.positive (2^30) (List.replicate 30 (2,1)))
#guard Certificate.rank 6 6 3 (fun x => x == 0 || x == 3) == 2

private def sampleArm : ThreePlane.Profile.VectorZ Unit 4
  | none => 2
  | some (_,j) => (j.val / 2 : ℕ)

#guard ((Choices.meet sampleArm 1 ()).map List.ofFn) ==
  [[0,0,0,0,1],[0,0,1,1,1]]
#guard ((Choices.lower sampleArm 0 1 ()).map List.ofFn) ==
  [[0,0,0,0,1],[0,0,1,1,1]]
#guard ((Choices.upper sampleArm 0 3 ()).map List.ofFn) == [[0,0,1,1,2]]

#print axioms mem_transition
#print axioms extend_support
#print axioms Certificate.search_one_iff
#print axioms Certificate.probe_sound
#print axioms Certificate.probe_none_iff
#print axioms Choices.mem_meet
#print axioms Choices.mem_lower
#print axioms Choices.mem_upper

end LRTable
