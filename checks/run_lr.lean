import ThreeGlobal.ExchangeLRAlgorithm
import Lean.Data.Json

/-!
Run with lean --run checks/run_lr.lean [--orbits] [JSON | --file PATH | -].
With no arguments read stdin. The JSON adapter is outside the proof.
-/

namespace RunLR

open Lean ThreePlane.Compute

-- Use decimal strings throughout. Even the first coordinate of a level
-- can equal a degree much larger than a JavaScript safe integer.
private def failure : InputError → Json
  | .height i h k => Json.mkObj [("test", "height"), ("label", toString i),
      ("actual", toString h), ("maximum", toString k)]
  | .width i r w m => Json.mkObj [("test", "width"), ("label", toString i),
      ("row", toString r), ("actual", toString w), ("maximum", toString m)]
  | .increase i j r a b => Json.mkObj [("test", "increase"), ("label", toString i),
      ("rows", toJson [toString j, toString r]), ("values", toJson [toString a, toString b])]
  | .area a b => Json.mkObj [("test", "area"), ("actual", toString a), ("required", toString b)]

private def display : Answer → Json
  | .invalid e => Json.mkObj [("outcome", "invalid"), ("failure", failure e)]
  | .zero => Json.mkObj [("outcome", "zero"), ("degree", "0")]
  | .positive d xs => Json.mkObj [("outcome", "positive"), ("degree", toString d),
      ("inner_first", toJson (xs.map fun (n, r) => (toString n, toString r)))]

private def field {α : Type} [FromJson α] (j : Json) (key : String) : Except String α := do
  let v ← j.getObjVal? key
  (fromJson? v).mapError fun msg => s!"{key}: {msg}"

private def solve (orbits : Bool) (j : Json) : Except String Json := do
  let k : Nat ← field j "k"
  let m : Nat ← field j "m"
  let parts : List (List Nat) ← field j "partitions"
  if orbits then
    match ThreePlane.Compute.LR.Orbit.report k m parts with
    | .error e => return display (.invalid e)
    | .ok xs =>
      let common := [("intersection_dimensions", toJson (xs.map toString)),
        ("ordered_pair_orbits", toJson (toString xs.length))]
      if xs.isEmpty then return Json.mkObj (("outcome", "zero") :: common)
      return Json.mkObj (("outcome", "positive") ::
        ("full_symmetric", toJson (decide (xs.length ≤ 2))) :: common)
  else
    return display (ThreePlane.Compute.LR.Pivot.algorithm k m parts)

-- Check number spelling before Json.parse can normalize -0 or 1e2.
private def checkNumbers (s : String) : Except String Unit := do
  let mut quoted := false
  let mut escaped := false
  let mut digit := false
  for c in s.toSlice do
    if escaped then escaped := false
    else if quoted && c == '\\' then escaped := true
    else if c == '"' then quoted := !quoted
    else if !quoted && (c == '-' || c == '.' || (digit && (c == 'e' || c == 'E'))) then
      throw "Expected nonnegative decimal integers without signs, fractions or exponents"
    digit := c.isDigit

def run (orbits : Bool) (s : String) : Except String Json := do
  checkNumbers s
  match ← Json.parse s with
  | .arr xs => return .arr (← xs.mapIdxM fun i j =>
      (solve orbits j).mapError fun msg => s!"problem[{i}]: {msg}")
  | j => solve orbits j

def input : List String → IO String
  | [] | ["-"] => do (← IO.getStdin).readToEnd
  | ["--file", path] => IO.FS.readFile path
  | ["--file"] => throw (IO.userError "Missing path after --file")
  | [s] => pure s
  | _ => throw (IO.userError "Expected JSON, --file PATH or stdin")

end RunLR

def main (args : List String) : IO UInt32 := do
  try
    let (orbits, rest) := match args with
      | "--orbits" :: tail => (true, tail)
      | _ => (false, args)
    let reply ← IO.ofExcept (RunLR.run orbits (← RunLR.input rest))
    IO.println reply.compress
    return 0
  catch e =>
    IO.eprintln e
    return 2
