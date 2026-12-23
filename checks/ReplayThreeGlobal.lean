import Lean.CoreM
import Lean.Replay

/-! Replay each new module from its full .olean data in an environment
containing just its external imports. Derived from checks/ReplayProject.lean. -/

open Lean

def projectName (name : Name) : Bool :=
  ((`ThreeGlobal).isPrefixOf name ||
      (`ThreePlane).isPrefixOf name ||
      (`ThreeCover).isPrefixOf name ||
      (`ThreeFlags).isPrefixOf name ||
      (`ThreeBridge).isPrefixOf name ||
      (`ThreeTest).isPrefixOf name ||
      (`Schubert).isPrefixOf name)

structure Inputs where
  seen : NameSet := {}
  ext : Array Import := #[]
  queue : Array (Name × ModuleData) := #[]

partial def collectProject (n : Name) (state : Inputs) : IO Inputs := do
  if state.seen.contains n then return state
  let path ← findOLean n
  let server := OLeanLevel.server.adjustFileName path
  let priv := OLeanLevel.private.adjustFileName path
  let parts ← readModuleDataParts #[path, server, priv]
  let some (data, _) := parts.back? | throw (IO.userError s!"missing data {n}")
  let mut st := {state with seen := state.seen.insert n}
  for dep in data.imports do
    if projectName dep.module then
      st ← collectProject dep.module st
    else if !st.ext.contains dep then
      st := {st with ext := st.ext.push dep}
  return {st with queue := st.queue.push (n, data)}

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unless args.isEmpty do throw (IO.userError "No arguments expected")
  let st ← collectProject `ThreeGlobal {}
  IO.println s!"Project modules {st.queue.size}, external imports {st.ext.size}"
  let (_, imports) ← importModulesCore st.ext |>.run
  let env ← finalizeImport imports st.ext {} 0 false false (isModule := true)
  for n in env.header.moduleNames do
    if projectName n then
      throw (IO.userError s!"project module in external environment {n}")
  let mut kernel := env.toKernelEnv
  let mut size := 0
  for (n, data) in st.queue do
    let mut cs := {}
    for key in data.constNames, ci in data.constants do
      cs := cs.insert key ci
    kernel ← kernel.replay cs
    IO.println s!"replayed {n} {cs.size}"
    size := size + cs.size
  IO.println s!"Passed {st.queue.size} modules with {size} constant entries"
