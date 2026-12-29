import ThreeGlobal.ExchangeComplexity
import Lean.Data.Json

/-! Batch comparison with exhaustive row choices and interval packings. -/

open Lean ThreePlane.Compute ThreePlane.Compute.LR
open ThreePlane.Compute.LR.Separation

private def rates : Prices := [(1,0),(1,1),(1,2),(2,1),(3,1),(1,4)]

private def observe (l : List (List Nat)) : Json :=
  let p := rows 4 l
  let s := remaining rates p 4
  let r := greedy (Fast.orbitGap l.length) s
  Json.arr #[toJson ((0 :: floors p 4).foldl max 0), toJson (s.sort (· ≤ ·)), toJson r.card]

def main (args : List String) : IO Unit := do
  let [path, dest] := args | throw (IO.userError "Expected input and output paths")
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let labels : Array (List (List Nat)) ← IO.ofExcept (fromJson? data)
  IO.FS.withFile dest .write fun h => do
    let mut n := 0
    for l in labels do
      h.putStrLn (observe l).compress
      n := n+1
      if n % 500 == 0 then h.flush
    IO.println s!"Checked {n} inputs"
