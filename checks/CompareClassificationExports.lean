import LeanExport.Parse

open Lean

def loadProof (file : System.FilePath) : IO (Std.HashMap Name ConstantInfo) :=
  IO.FS.withFile file .read fun h => do
    let records ← LeanExport.parseStream (.ofHandle h)
    return records.constMap

def main (args : List String) : IO Unit := do
  let [spec,full] := args | throw <| IO.userError "two exports required"
  let s ← loadProof spec
  IO.println s!"Statement and dependencies {s.size}"
  let f ← loadProof full
  IO.println s!"Full proof and dependencies {f.size}"
  let mut count := 0
  for (n,ci) in s do
    unless (`OrdinarySchubert).isPrefixOf n do continue
    let some d := f[n]? | throw <| IO.userError s!"Missing {n}"
    unless ci == d do throw <| IO.userError s!"Mismatch {n}"
    count := count + 1
  unless count > 10 do throw <| IO.userError "Empty signature"
  IO.println s!"All {count} declarations of the independently exported specification namespace agree."
  for (statement,proof) in [(`OrdinarySchubert.Forward,`OrdinarySchubert.forward),(`OrdinarySchubert.Classification,`OrdinarySchubert.classification)] do
    let some (.thmInfo t) := f[proof]? | throw <| IO.userError s!"Not a theorem {proof}"
    unless t.type == mkConst statement && s.contains statement do
      throw <| IO.userError s!"Statement mismatch {statement}"
    IO.println s!"{proof} proves exactly {statement}"
