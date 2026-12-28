import ThreeGlobal.ExchangeResolventAction
import Lean.Data.Json

/-!
Command-line adapter for the verified Lean functions. The JSON protocol
and this formatter are outside the mathematical proof. See PartitionChecks.
-/

namespace RunPartitions

open Lean ThreePlane ThreePlane.Frame ThreePlane.Compute

def failure (e : InputError) : Json :=
  let reason := match e with
    | .height i h k => Json.mkObj [("test", "height"), ("label", toJson i),
        ("actual", toJson h), ("maximum", toJson k)]
    | .width i r w m => Json.mkObj [("test", "width"), ("label", toJson i),
        ("row", toJson r), ("actual", toJson w), ("maximum", toJson m)]
    | .increase i j r a b => Json.mkObj [("test", "increase"), ("label", toJson i),
        ("rows", toJson [j,r]), ("values", toJson [a,b])]
    | .area a b => Json.mkObj [("test", "area"), ("actual", toJson a), ("required", toJson b)]
  Json.mkObj [("outcome", "invalid"), ("failure", reason)]

def display : Answer → Json
  | .invalid e => failure e
  | .zero => Json.mkObj [("outcome", "zero"), ("degree", toJson (0 : ℕ))]
  | .positive d xs => Json.mkObj [("outcome", "positive"), ("degree", toJson d),
      ("inner_first", toJson (xs.map fun a => [a.1,a.2])),
      ("ordered_counts", toJson (Exchange.Wreath.towerCounts xs)),
      ("group_order", toJson (Exchange.Wreath.towerOrder xs))]

def monomials {i n : ℕ} (p : Raw ↥(strictIndices (Fin i) n) ℤ) : Json :=
  toJson (p.map fun a => Json.mkObj [("integer", toJson a.2),
    ("variables", toJson (a.1.map fun x => [x.val.1.val,x.val.2.1.val,x.val.2.2.val]))])

def equation (k m : ℕ) (l : List (List ℕ)) : Json :=
  match Resolvent.fromPartitions k m l with
  | .error e => failure e
  | .ok q => Json.mkObj [("outcome", "polynomial"),
      ("terms", toJson (q.map fun a => Json.mkObj [("power", toJson a.1.length),
        ("numerator", monomials a.2.1), ("denominator", monomials a.2.2)]))]

def parse (args : List String) : Except String Json := do
  let (poly, raw) := match args with
    | "--equation" :: rest => (true, rest)
    | rest => (false, rest)
  let [a,b,c] := raw | throw "Expected [--equation] k m '[[...],...]'"
  let some k := a.toNat? | throw "Expected a nonnegative row count"
  let some m := b.toNat? | throw "Expected a nonnegative width"
  let l : List (List ℕ) ← fromJson? (← Json.parse c)
  return if poly then equation k m l else display (byPartitions k m l)

end RunPartitions

def main (args : List String) : IO UInt32 := do
  match RunPartitions.parse args with
  | .ok reply => IO.println reply.compress; return 0
  | .error problem => IO.eprintln problem; return 2
