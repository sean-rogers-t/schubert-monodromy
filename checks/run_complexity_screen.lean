import ThreeGlobal.ExchangeComplexityScreen
import Lean.Data.Json

/-!
Small executable adapter for checks/verify_complexity_screen.py. The arithmetic
batches need not have total area km. Only selected solver cases request
classification. JSON conversion and comparison are outside the proof.
-/

namespace ScreenCheck

open Lean ThreePlane.Compute ThreePlane.Compute.LR.Separation
open ThreePlane.Compute.LR.Complexity

structure Job where
  k : Nat
  m : Nat
  labels : List (List Nat)
  classify : Bool
  deriving FromJson

private def display : Answer → Json
  | .invalid (.height _ _ _) => toJson "height"
  | .invalid (.width _ _ _ _) => toJson "width"
  | .invalid (.increase _ _ _ _ _) => toJson "increase"
  | .invalid (.area _ _) => toJson "area"
  | .zero => toJson "zero"
  | .positive d xs => Json.mkObj [("degree", toJson d), ("levels", toJson xs)]

private def evaluate (job : Job) : Json :=
  let ⟨k,m,l,run⟩ := job
  let rows := Saving.prepare k l
  let terms := (List.range (k+1)).map fun a => rows.map (Saving.term k a)
  Json.mkObj [
    ("terms", toJson terms),
    ("reads", toJson (Saving.prefixReads k rows)),
    ("tests", toJson (Screen.tests k m l.length)),
    ("clear", toJson (Saving.check k m l)),
    ("accepts", toJson (Screen.accepts k m l)),
    ("reflect", toJson (decide (Screen.reflect k m))),
    ("answer", if run then display (Screen.solve k m l) else .null)]

def runFile (path : String) : IO Unit := do
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let jobs : List Job ← IO.ofExcept (fromJson? data)
  IO.println (toJson (jobs.map evaluate)).compress

end ScreenCheck

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected one JSON input path")
  ScreenCheck.runFile path
