import checks.PartitionConsumer
import ThreeGlobal.ExchangeComplexityTicketCost
import ThreeGlobal.ExchangeComplexityTicketDyadic

/-! Check the generic dispatcher, menu collisions and unshortened general-rank calls. -/

namespace OrdinarySchubert.Partitions.LRTicket

open ThreePlane.Compute ThreePlane.Compute.LR

theorem all_inputs (kernel : Packed.Kernel) :
    Correct (Packed.algorithm kernel) Answer.invalid Answer.zero Answer.positive := by
  rw [show Packed.algorithm kernel = classify from
    funext fun k => funext fun m => funext (Packed.algorithm_eq kernel k m)]
  exact correct

theorem sparse_inputs :
    Correct (Packed.algorithm Packed.dyadic) Answer.invalid Answer.zero Answer.positive :=
  all_inputs Packed.dyadic

#print axioms all_inputs
#print axioms sparse_inputs
#print axioms Packed.pick_best
#print axioms Packed.trace_eq
#print axioms Packed.menuBound_exp
#print axioms Packed.round_le_layer

private def atom (s v : ℤ) : DP.Ticket 0 0 0 0 0 :=
  ⟨0,Product.emptyPart 0 0,Product.emptyPart 0 0,s,v⟩

-- The first ticket loses on score and the second loses on profit.
-- The two positions have identical menus.
private def menu : DP.Menu ℕ 0 0 0 0 0 :=
  fun _ => [atom 3 100,atom (-4) (-20),atom (-4) (-8)]

#guard (Packed.pack menu 0).map Packed.valueOf == [(-4,-8)]
#guard (Packed.best Packed.hybrid menu [0,1] (-8)).map DP.State.value == some (-16)
#guard (Packed.best Packed.dyadic menu [0,1] (-8)).map DP.State.value == some (-16)
#guard (Packed.best Packed.dyadic menu [0,1] (-9)).isNone
#guard (DP.pick menu [0,1] 6).map DP.State.value == some 200
#guard (Packed.best Packed.dyadic menu [0,1] 6).isNone

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Pair ThreePlane.Exchange

private def cuts := [[4,2],[4,1],[2,1,1],[1,1,1],[1],[1]]

-- The first lower trial of a nontrivial 4 × 5 problem. Its raw tickets
-- collapse to a single shape pair per label. Both cuts are needed.
private def lowerDiagnostic (k m : ℕ) (l : List (List ℕ)) : Bool :=
  match h : validate k m l with
  | some _ => false
  | none =>
    let s := ((validate_eq_none_iff k m l).mp h).2
    let e := Equiv.refl (Fin l.length)
    let r := (Fast.memo e (ranks (heights s) k)).get
    let a := (Packed.base Packed.dyadic e r).get
    let c := dims (Fin l.length) (k+m) - (r+r-a)
    let xs := DP.labels e
    let offered := (DP.downward r c).offered 4
    let winner := (DP.downward r c).offered 3
    euler r c == 2 &&
    xs.map (fun i => (offered i).length) == [5,5,2,1,2,2] &&
    xs.all (fun i => (Packed.pack offered i).length == 1) &&
    Score.bill (fun _ _ => 0) offered xs == 34 &&
    Packed.bill (fun _ _ => 0) offered xs == 12 &&
    Score.bill (fun _ _ => 0) winner xs == 225 &&
    Packed.bill (fun _ _ => 0) winner xs == 131

#guard lowerDiagnostic 4 5 cuts

private def both (k m : ℕ) (l : List (List ℕ)) (expected : Answer) : Bool :=
  Packed.algorithm Packed.hybrid k m l == expected &&
    Packed.algorithm Packed.dyadic k m l == expected

#guard both 4 5 cuts (.positive 6 [(3,1),(2,1)])
#guard both 4 4 [[1],[2,1],[2,1,1],[3,3,2]] (.positive 4 [(4,1)])
#guard both 3 3 [[3,3],[1,1,1]] .zero
#guard both 0 7 [[],[]] (.positive 1 [])
#guard both 5 4 [[4],[1,3]] (.invalid (.increase 1 0 1 1 3))
#guard both 2 (2*10^120) (List.replicate 4 [10^120]) (.positive (10^120+1) [(10^120+1,1)])

private def block := [[2,2],[2,2],[5],[1,1,1,1,1]]
#guard Packed.fromPartitions Packed.dyadic 6 6 (block ++ block) == .positive 12 [(4,2),(2,1)]
#guard Packed.fromPartitions Packed.dyadic 6 6 (List.replicate 4 [1] ++ List.replicate 2 [4,4] ++
  List.replicate 2 [2,2,2,2]) == .positive 12 [(2,1),(4,2)]

run_cmd Lean.logInfo "Matched ticket compression and public action controls"

end OrdinarySchubert.Partitions.LRTicket
