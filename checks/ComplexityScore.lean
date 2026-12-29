import checks.PartitionConsumer
import ThreeGlobal.ExchangeComplexityScoreCost
import ThreeGlobal.ExchangeComplexityDyadicPublic

/-!
Check the shape-only dynamic program, the two public implementations and
their interpretation on the full set of generic solution subspaces.
-/

namespace OrdinarySchubert.Partitions.LRScore

open ThreePlane.Compute ThreePlane.Compute.LR

theorem all_inputs : Correct Score.algorithm Answer.invalid Answer.zero Answer.positive := by
  rw [show Score.algorithm = classify from
    funext fun k => funext fun m => funext (Score.algorithm_eq k m)]
  exact correct

theorem dyadic_inputs :
    Correct Score.Dyadic.algorithm Answer.invalid Answer.zero Answer.positive := by
  rw [show Score.Dyadic.algorithm = classify from
    funext fun k => funext fun m => funext (Score.Dyadic.algorithm_eq k m)]
  exact correct

#print axioms all_inputs
#print axioms dyadic_inputs
#print axioms Score.meet_safe
#print axioms Score.score_floor
#print axioms Score.pick_best
#print axioms Score.round_le_layer
#print axioms Score.trace_eq

private def atom (s v : ℤ) : DP.Ticket 0 0 0 0 0 :=
  ⟨0,Product.emptyPart 0 0,Product.emptyPart 0 0,s,v⟩

-- All choices have the same shapes. Smaller score wins even at much
-- lower profit. Equal scores must choose the larger signed profit.
private def demo : DP.Menu ℕ 0 0 0 0 0 :=
  fun _ => [atom 3 100,atom (-4) (-20),atom (-4) (-8)]

#guard (Score.best demo [0,1] (-8)).map DP.State.value == some (-16)
#guard (Score.Dyadic.best demo [0,1] (-8)).map DP.State.value == some (-16)
#guard (Score.best demo [0,1] (-9)).isNone

-- A target strictly above the achievable minimum gives a counterexample
-- to dropping the floor hypothesis in the abstract menu theorem.
#guard (DP.pick demo [0,1] 6).map DP.State.value == some 200
#guard (Score.best demo [0,1] 6).isNone
#guard (Score.Dyadic.best demo [0,1] 6).isNone

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Pair ThreePlane.Exchange

private def cuts := [[4,2],[4,1],[2,1,1],[1,1,1],[1],[1]]

-- The meeting at center 2. For the last two arms the ten old states
-- collapse to six. For the full trial compare attempts and emissions.
private def meetingDiagnostic (k m : ℕ) (l : List (List ℕ)) : Bool :=
  match h : validate k m l with
  | some _ => false
  | none =>
    let s := ((validate_eq_none_iff k m l).mp h).2
    let r := Fast.memo (Equiv.refl _) (ranks (heights s) k)
    let menu := (DP.meetings r.get).offered 2
    let xs := DP.labels (Equiv.refl (Fin l.length))
    let ys := xs.drop 4
    (DP.compute Product.transition Product.transition menu ys).length == 10 &&
    (Score.compute Product.transition Product.transition menu ys).length == 6 &&
    Fast.Cost.bill (fun _ _ => 0) menu xs == 324 &&
    DP.candidates menu xs == 98 &&
    Score.bill (fun _ _ => 0) menu xs == 234 + 83

#guard meetingDiagnostic 4 5 cuts

private def both (k m : ℕ) (l : List (List ℕ)) (expected : Answer) : Bool :=
  Score.algorithm k m l == expected && Score.Dyadic.algorithm k m l == expected

#guard both 4 5 cuts (.positive 6 [(3,1),(2,1)])
#guard both 4 4 (List.replicate 4 [2,2]) (.positive 6 [(4,2)])
#guard both 4 6 [[2,2,2],[1],[4],[2,2,2],[1],[4],[1],[1]] (.positive 6 [(2,1),(3,1)])
#guard both 6 4 (List.replicate 4 [2,2,2]) (.positive 10 [(5,2)])
#guard both 4 4 [[1],[2,1],[2,1,1],[3,3,2]] (.positive 4 [(4,1)])
#guard both 3 3 [[3,3],[1,1,1]] .zero
#guard both 0 7 [[],[]] (.positive 1 [])
#guard both 4 5 [[3,2,1,0,0]] (.invalid (.height 0 5 4))
#guard both 5 4 [[4],[1,3]] (.invalid (.increase 1 0 1 1 3))
#guard both 2 (2*10^120) (List.replicate 4 [10^120]) (.positive (10^120+1) [(10^120+1,1)])

-- These go through the general-rank core even if an outer shortcut applies.
private def block := [[2,2],[2,2],[5],[1,1,1,1,1]]
#guard Score.fromPartitions 6 6 (block ++ block) == .positive 12 [(4,2),(2,1)]
#guard Score.Dyadic.fromPartitions 6 6 (block ++ block) == .positive 12 [(4,2),(2,1)]
#guard Score.Dyadic.fromPartitions 6 6 (List.replicate 4 [1] ++ List.replicate 2 [4,4] ++
  List.replicate 2 [2,2,2,2]) == .positive 12 [(2,1),(4,2)]

run_cmd Lean.logInfo "Matched score compression and public action controls"

end OrdinarySchubert.Partitions.LRScore
