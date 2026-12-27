import ThreeGlobal
import Lean.Replay
import Lean.Util.FoldConsts

/-!
Check even repeated theorem bodies. The project replay verifies dependencies
in order but may suppress a second proof with a name and type already present.
This supplementary check uses the completed imports, assigns a distinct fresh
name to every stored theorem entry and submits each proof under that name.
No declaration is added to the project environment.
-/

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let base := env.checked.get
  let roots := [`ThreeGlobal,`ThreePlane,`ThreeCover,`ThreeFlags,`ThreeBridge,`ThreeTest,`Schubert]
  let mut raw : NameSet := {}
  let mut owner : NameSet := {}
  let mut bodies : Std.HashMap Name ConstantInfo := {}
  let mut todo : Array Name := #[]
  for src in env.header.moduleNames, data in env.header.moduleData do
    unless roots.any (·.isPrefixOf src) do continue
    unless data.constNames.size == data.constants.size do throwError "Truncated data in {src}"
    for n in data.constNames, ci in data.constants do
      unless n == ci.name do throwError "Mismatched entry {n}"
      if ci.isAxiom then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then continue
      for u in ci.getUsedConstantsAsSet do todo := todo.push u
      let .thmInfo t := ci | continue
      if ci.getUsedConstantsAsSet.contains n then throwError "Self reference {n}"
      let some (.thmInfo ref) := base.find? n | throwError "Missing theorem {n}"
      unless t.type == ref.type && t.levelParams == ref.levelParams do
        throwError "Statement mismatch {n}"
      raw := raw.insert n
      let some i := env.getModuleIdxFor? n | throwError "No owner {n}"
      let canonical := env.header.moduleNames[i.toNat]!
      if roots.any (·.isPrefixOf canonical) then
        owner := owner.insert n
      else
        logInfo m!"Shared theorem {n} in {src}, indexed under {canonical}"
      let fresh := Name.num `ClassificationReplay bodies.size
      if (base.find? fresh).isSome then throwError "Existing name {fresh}"
      bodies := bodies.insert fresh (.thmInfo {t with name := fresh, all := [fresh]})
  let mut seen : NameSet := {}
  let mut ax : NameSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := base.find? n | throwError "Missing {n}"
    if c.isUnsafe || c.isPartial then throwError "Unsafe or partial dependency {n}"
    if c.isAxiom then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throwError "Unexpected axiom {n}"
      ax := ax.insert n
    for u in c.getUsedConstantsAsSet do
      unless seen.contains u do todo := todo.push u
  logInfo m!"Project-indexed theorems {owner.size}, distinct stored theorem names {raw.size}"
  logInfo m!"Dependencies of every safe entry use axioms {ax.toList}"
  if bodies.isEmpty then throwError "No theorem bodies"
  let checked ← base.replay bodies
  for (n, _) in bodies do
    let some (.thmInfo _) := checked.find? n | throwError "Missing replay {n}"
  logInfo m!"Rechecked {bodies.size} stored theorem bodies under distinct names"
