import ThreeGlobal.ExchangeLRAlgorithm

/-!
Run in the verified build with `lean --run checks/bench_lr.lean`.
These are measurements of interpreted Lean, excluding imports and process startup.
The tests require exact equality before printing a line.
-/

open ThreePlane.Compute ThreePlane.Compute.LR

private def check (h : Nat) : IO Unit := do
  let rest := ((List.range 32).map (fun j => 10^160 + j+1)) ++ [2,7,40]
  let weights := (rest.sum-2*h) :: rest
  let start ← IO.monoNanosNow
  let d := Plan.solve weights
  let mid ← IO.monoNanosNow
  let e := Pivot.solve weights
  let stop ← IO.monoNanosNow
  unless d == e do throw (IO.userError "plan disagreement")
  let prev := Plan.charge weights
  let cost := Pivot.charge weights
  IO.println s!"h={h} degree={e} baseline={prev} pivot={cost} baseline_us={(mid-start)/1000} pivot_us={(stop-mid)/1000}"
  (← IO.getStdout).flush

private def full (k m : Nat) (parts : List (List Nat)) (expect : Answer)
    (centers : List Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let ans := Pivot.algorithm k m parts
  let mid ← IO.monoNanosNow
  let dims := (Orbit.report k m parts).toOption
  let stop ← IO.monoNanosNow
  unless ans == expect && dims == some centers do throw (IO.userError "unexpected output")
  IO.println s!"box={k}x{m} input={parts} result={repr ans} centers={centers} full_us={(mid-start)/1000} orbits_us={(stop-mid)/1000}"
  (← IO.getStdout).flush

def main : IO Unit := do
  for h in [41,410,4100,41000] do check h
  full 4 4 (List.replicate 4 [2,2]) (.positive 6 [(4,2)]) [0,2,4]
  full 4 6 [[2,2,2],[1],[4],[2,2,2],[1],[4],[1],[1]] (.positive 6 [(2,1),(3,1)]) [0,2,4]
  full 4 6 [[1,1,1],[2],[5],[1,1,1],[2],[5],[2],[2]] (.positive 6 [(3,1),(2,1)]) [0,2,4]
  full 6 6 (List.replicate 4 [3,3,3]) (.positive 20 [(6,3)]) [0,2,4,6]
