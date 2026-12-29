import ThreeGlobal.ExchangeComplexityExactDet
import ThreeGlobal.ExchangeComplexitySuffixMeeting
import ThreeGlobal.ExchangeComplexitySavingRaw

/-!
# Exact-height rectangle tensor control

Check all cells in the same boxes as the independent tableau fixture
in ComplexityTensor.lean. Recompute the visit count from the number of
partitions in each height and area, independently of the sweep code.
-/

namespace ComplexityExact

open ThreePlane.Compute.LR.Product

private def expected (k m : ℕ) : ℕ :=
  let P := (k+m).choose k
  let H := Hybrid.width k m
  -- Summing r times the exact-height counts gives m * choose(k+m-1,k-2)
  -- when k is at least two. No backward passes are needed in smaller heights.
  let fwd := if k = 0 then 0 else (k+1)*H
  let inv := if k < 2 then 0 else m * (k+m-1).choose (k-2)
  let xs := parts k m
  let projected := (xs.map fun x =>
    (xs.map fun y =>
      if size y = 0 then 1 else (xs.filter fun z => size z = size x + size y).length).sum).sum
  P^2 * (fwd + inv) + projected

private def reducedExpected (k m : ℕ) : ℕ :=
  let q := k-1
  let U := Hybrid.width q m
  let fwd := if q = 0 then 0 else (k+1)*U
  let inv := if q < 2 then 0 else m * (q+m-1).choose (q-2)
  let xs := parts k m
  let inputs := xs.filter fun x => if h : 0 < k then get x ⟨k-1,by omega⟩ == 0 else true
  let projected := (inputs.map fun x =>
    (inputs.map fun y =>
      if size y = 0 then 1 else (xs.filter fun z => size z = size x + size y).length).sum).sum
  inputs.length * xs.length * (fwd + inv) + projected

private def check (k m visits reduced : ℕ) : Bool :=
  let I := index k m
  let old := Atlas.build I
  let T := Atlas.Exact.build I
  let D := Atlas.Det.build I
  let W := Hybrid.width k m
  let P := I.items.length
  T.2 == visits && T.2 == expected k m &&
    (k+1) * P^2 * Hybrid.width k m ≤ T.2 &&
    T.2 ≤ Atlas.Exact.multiplier k * P^2 * Hybrid.width k m &&
    D.2 == reduced && D.2 == reducedExpected k m &&
    (k+1) * W^3 ≤ 2*D.2 && D.2 ≤ (2*k+1) * W^3 &&
    (I.items.all fun x => I.items.all fun y => I.items.all fun z =>
      let w := Atlas.coeff old.1 x y z
      Atlas.coeff T.1 x y z == w && Atlas.Det.coeff D.1 x y z == w)

#guard check 0 0 1 1
#guard check 0 5 1 1
#guard check 4 0 6 6
#guard check 1 5 93 1
#guard check 2 3 1577 144
#guard check 3 2 3277 888
#guard check 3 3 22407 3997

/-- Compare complete ordered lists, including immediate branches. -/
private def supports (k m : ℕ) : Bool :=
  let I := index k m
  let next := Atlas.Exact.prep (Thunk.mk fun _ => I)
  let det := Atlas.Det.prep (Thunk.mk fun _ => I)
  I.items.all fun x => I.items.all fun y =>
    next.query x y == transitionAt I x y && det.query x y == next.query x y &&
    Atlas.tests x y ≤ Hybrid.width k m

#guard supports 2 3
#guard supports 3 2

#print axioms Atlas.Exact.prior_positive
#print axioms Atlas.Exact.tensor
#print axioms Atlas.Exact.step_eq
#print axioms Atlas.Exact.tensor_floor
#print axioms Atlas.Exact.tensor_bounds

example {k m : ℕ} (I : Index k m) :
    (k+1) * (k+m).choose k ^ 2 * Hybrid.width k m ≤ (Atlas.Exact.build I).2 ∧
      (Atlas.Exact.build I).2 ≤ (2*k+1) * (k+m).choose k ^ 2 * Hybrid.width k m :=
  Atlas.Exact.tensor_bounds I

#print axioms Atlas.Det.normalize
#print axioms Atlas.Det.tensor
#print axioms Atlas.Det.tensor_bounds
#print axioms Atlas.Det.step_eq

example {k m : ℕ} (I : Index k m) :
    (k+1) * Hybrid.width k m ^ 3 ≤ 2*(Atlas.Det.build I).2 ∧
      (Atlas.Det.build I).2 ≤ (2*k+1) * Hybrid.width k m ^ 3 :=
  Atlas.Det.tensor_bounds I

open ThreePlane.Compute.LR ThreePlane.Pair ThreePlane.Profile Atlas.Suffix

#print axioms grid_count
#print axioms vertical
#print axioms Atlas.Suffix.retain
#print axioms retain_count
#print axioms grade_count
#print axioms active_count
#print axioms forced
#print axioms bill_lower
#print axioms meeting_offered
#print axioms Atlas.Suffix.centers
#print axioms meeting_bill

example {ι : Type} [DecidableEq ι] {n k m R B : ℕ} (pos : 0 < R)
    (menu : DP.Menu ι n k m R B) (l : List ι)
    (room : l.length ≤ B) (offered : Offered menu l) :
    (l.length / R^2 + 1)^(R-1) ≤ (states menu l).length :=
  grid_count pos (Atlas.Suffix.retain pos menu l room offered)

example {ι : Type} [DecidableEq ι] {K m t : ℕ}
    (r : VectorZ ι (K+m)) (center : r none = K) (hk : 4 ≤ K) (wide : K ≤ m)
    (pre l : List ι) (shape : ∀ i ∈ l, ∀ j, r (some (i,j)) = wall K m j.val)
    (hB : l.length ≤ m-(K-2)) (room : 2*t ≤ l.length) :
    t * (t/(K-2)^2 + 1)^(2*((K-2)-1)) ≤
      Packed.bill Atlas.tests ((DP.meetings r).offered 2) (pre ++ l) :=
  meeting_bill r center hk wide pre l shape hB (fun _ _ => le_rfl) room

/-- An isolated suffix of eight arms. The trial need never pass the final score test. -/
private def sample : VectorZ (Fin 8) (4+10)
  | none => 4
  | some (_,j) => wall 4 10 j.val

private def menu := (DP.meetings sample).offered 2
private def chain := List.finRange 8

example : 16 ≤ Packed.bill Atlas.tests menu chain := by
  exact meeting_bill (K := 4) (m := 10) (t := 4) sample rfl (by decide) (by decide)
    [] chain (fun _ _ _ => rfl) (by decide) (f := Atlas.tests) (fun _ _ => le_rfl) (by decide)

#guard (menu 0).length == 6
#guard
  let v := states menu chain
  v.length == 46 && (v.filter (active 8)).length == 5
#guard Packed.bill Atlas.tests menu chain == 3736

open Separation

#print axioms Saving.jumps
#print axioms Saving.possible
#print axioms Saving.cap_eq
#print axioms Saving.maximizing
#print axioms Saving.total_le

example {k a : ℕ} (v : Fin k → ℕ) (ha : a ≤ k) :
    Saving.discount v a = ((Saving.ordered v).take a).sum - Saving.offset k a := by
  rw [Saving.discount,Saving.cap_eq v ha]

private def tied : Fin 4 → ℕ := ![3,3,0,0]
#guard Saving.ordered tied == [4,3,3,2]
#guard Saving.discount tied 2 == 2
#guard (∑ j, rebate tied 2 j) == 3
#guard (List.range 5).all fun a =>
  Saving.cap tied a == ((Saving.ordered tied).take a).sum

/- The compiled preparation function returns a partial application capturing
one thunk, outside the arguments to the individual product query. -/
open Lean in
run_cmd do
  let env ← Lean.getEnv
  for (prep,readerName) in [(``Atlas.Exact.prep,``Atlas.read),(``Atlas.Det.prep,``Atlas.Det.read)] do
    let some ir := Lean.IR.findEnvDecl env prep
      | throwError "No compiler IR for {prep}"
    let [_,tail] := (toString ir).splitOn "Thunk.mk"
      | throwError "Expected one shared thunk in {prep}"
    unless tail.contains s!"pap {readerName}" do
      throwError "Expected a partial application of {readerName} in {prep}"

/- The optional strictness supplement in ranks four and five. -/
#print axioms Saving.Example.distinction
#print axioms Saving.Example.dual_independent
#print axioms Saving.Example.screen

private def strictExample (k b : ℕ) : Bool :=
  let m := 2*b-1
  let r := Saving.Example.encode (Saving.Example.exampleList k m b)
  let p := ThreePlane.Compute.rows k r
  (ThreePlane.Compute.validate k m r).isNone &&
    Complexity.Screen.accepts k m r &&
    !(decide (Separation.Reject p m 2))

#guard strictExample 4 4
#guard strictExample 5 7

end ComplexityExact
