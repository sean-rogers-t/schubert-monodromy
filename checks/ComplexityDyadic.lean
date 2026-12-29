import ThreeGlobal.ExchangeComplexityDyadicPublic
import ThreeGlobal.ExchangeComplexitySweep

/-! Executable controls for disjoint boxes, mixed prefixes, bottom-up sweeps and plan selection. -/

namespace ComplexityDyadic

open ThreePlane.Compute.LR.Product

private def intervals : Bool :=
  (List.range 16).all fun a => (List.range 16).all fun b =>
    let ts := Dyadic.cover 4 a b
    ts.length ≤ 8 && (List.range 17).all fun x =>
      Dyadic.common (Dyadic.path 4 x) ts == if a ≤ x ∧ x < b then 1 else 0

#guard intervals

/-- Force sparse queries even when the small rectangle would select the scan. -/
private def boxes (k m : ℕ) : Bool :=
  let xs := parts k m
  let f := fun z : Part k m => (level z + 3)^2
  let table := Dyadic.build xs f
  let I := index k m
  let allStrips := Sweep.horizontal I f
  xs.all fun z =>
    (Dyadic.ancestors z).length == Dyadic.depth m ^ k &&
    (Dyadic.cells z).length ≤ (2 * Dyadic.depth m) ^ k &&
    Dyadic.query table z == liftRow xs f z &&
    atPart allStrips z == liftRow xs f z

#guard [(0,0),(0,7),(7,0),(1,6),(2,4),(3,4),(4,4),(6,3)].all fun (k,m) => boxes k m

private def mixed (k m : ℕ) : Bool :=
  let I := index k m
  let f := fun z : Part k m => (level z + 1) * 3
  (List.range (k*m+2)).all fun a =>
    let xs := bucket I.layers a
    let table := Grade.prepare xs f
    I.items.all fun z => Grade.query table a z == liftRow xs f z

#guard [(0,0),(0,6),(4,0),(1,6),(2,4),(3,4),(4,3),(5,2)].all fun (k,m) => mixed k m

/-- The 700 sources have area 1399 and the 701 targets have area 1400.
Their values are the numbers of predecessors after adding one box.
Construct just these grades to avoid allocating the full partition index. -/
private def two (a b : ℕ) (ba : b ≤ a) (am : a ≤ 1400) : Part 2 1400 :=
  ofRows (fun i => if i.val = 0 then a else b)
    (by intro i j h; dsimp only; split_ifs <;> omega)
    (by intro i; split <;> omega)

private def middle : Bool :=
  let xs := (List.finRange 700).map fun i => two (1399-i.val) i.val (by omega) (by omega)
  let zs := (List.finRange 701).map fun j => two (1400-j.val) j.val (by omega) (by omega)
  let table := Dyadic.build xs (fun _ => 1)
  Dyadic.work 2 1400 xs.length zs.length == 423984 &&
    Dyadic.cost 2 1400 xs.length zs.length == 16120 &&
    Range.cost 2 1400 xs.length zs.length == 490700 &&
    zs.all fun z =>
      let i := get z ⟨1,by decide⟩
      Dyadic.query table z == if i = 0 ∨ i = 700 then 1 else 2

#guard middle

/-- The three-row example reaches the mixed-prefix plan within the full
adaptive multiplication. Both the dense and the direct plan cost more. -/
private def selected : Bool :=
  let I := index 3 40
  let xs := [[20,20,20],[20,20,19],[1,0,0]]
  match xs.mapM (fun u => I.items.find? fun x => key x == u) with
  | none => false
  | some labels =>
    (bucket I.layers 59).length == 220 &&
    (bucket I.layers 60).length == 221 &&
    Dyadic.degreeWithCost labels == (1,23828) &&
    Hybrid.degreeWithCost labels == (1,39011) &&
    Create.degreeWithCost labels == (1,48620)

#guard selected

private def coefficients : Bool :=
  let I := index 4 6
  let find := fun u => I.items.find? fun x => key x == u
  match find [3,2,1,0],find [5,4,2,1] with
  | some x,some z =>
    let p := Dyadic.multiplyWithCost I (seed x) x
    atPart p.1.data z == 4 &&
      (Dyadic.transitionWithCost I x x).1 == transition x x &&
      (Dyadic.degreeWithCost [dual z,x,x]).1 == 4
  | _,_ => false

#guard coefficients

#print axioms Sweep.horizontal_eq
#print axioms Sweep.visits_eq
#print axioms Sweep.reads_le
#print axioms Grade.tabulate_eq
#print axioms Grade.telescope_eq
#print axioms Grade.query_eq
#print axioms Grade.visits_le
#print axioms Dyadic.budget_grade
#print axioms Dyadic.common_interval
#print axioms Dyadic.query_eq
#print axioms Dyadic.key_visits
#print axioms Dyadic.budget_envelope
#print axioms Dyadic.transitionWithCost_spec
#print axioms Dyadic.degreeWithCost_spec
#print axioms ThreePlane.Compute.LR.Score.Dyadic.algorithm_eq
#print axioms ThreePlane.Compute.LR.Score.Dyadic.positive

end ComplexityDyadic
