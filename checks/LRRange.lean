import ThreeGlobal.ExchangeLRHybridRun

/-! Test the cumulative transform even on small rectangles
where the default would always select scanning. -/
namespace LRRange
open ThreePlane.Compute.LR.Product

private def verify (k m : ℕ) : Bool :=
  let I := index k m
  let f := fun z : Part k m => (level z+3)^2
  let table := Range.zeta I (memo I.items f)
  I.items.all fun z =>
    atPart table z == (I.items.map fun x =>
      if ∀ i, get x i ≤ get z i then f x else 0).sum &&
    Range.query table z == liftRow I.items f z &&
    (Range.queryWithCost table z).1 == Range.query table z

#guard [(0,0),(0,7),(7,0),(1,6),(2,4),(3,4),(4,4),(6,3)].all fun (k,m) => verify k m

-- The middle grades have 123 and 126 elements. Scanning costs 15,498.
-- This example actually selects the batched method and has degree one.
private def forced : Bool :=
  let I := index 4 14
  let xs := [[7,7,7,7],[7,7,7,6],[1,0,0,0]]
  match xs.mapM (fun u => I.items.find? fun x => key x == u) with
  | none => false
  | some labels =>
    Hybrid.degreeWithCost labels == (1,14379) &&
    Hybrid.degree labels == 1 && Create.degreeWithCost labels == (1,15498)

#guard forced
run_cmd Lean.logInfo "Matched LR cumulative controls"
end LRRange
