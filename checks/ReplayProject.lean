import Lean.CoreM
import Lean.Replay

/-!
# Replay every project module against one external environment

Run after `lake build` with `lake env lean --run checks/ReplayProject.lean`.
Like LeanChecker in Lean 4.37.1, read the most private part of each module
and use Kernel.Environment.replay. The difference is that we load the
external imports once and extend the checked environment in dependency order.
No project module is accepted as an initial import. With the optional
argument Gap, include the quantitative comparison and all its dependencies.
-/

open Lean

def projectName (name : Name) : Bool :=
  (`Schubert).isPrefixOf name || (`Gap).isPrefixOf name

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
  let root ← match args with
  | [] => pure `Schubert
  | ["Gap"] => pure `Gap
  | _ => throw (IO.userError "Usage: lean --run checks/ReplayProject.lean [Gap]")
  let st ← collectProject root {}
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
