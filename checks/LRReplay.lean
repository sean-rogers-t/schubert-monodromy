import Lean.CoreM
import Lean.Replay

/-!
# Replay the LR project and all its consumers from disk

Adapted from ReplayThreeGlobal. The argument list names the roots of the
import graph. Project modules use all three olean parts. Traditional check
files have just one. The initial kernel is built solely from the external
imports, and every project dependency is processed before its consumers.
A separate pass rechecks even the theorem bodies with repeated names.
-/

open Lean

namespace LRReplay

def localModule (name : Name) : Bool :=
  [`ThreeGlobal, `ThreePlane, `ThreeCover, `ThreeFlags, `ThreeBridge,
   `ThreeTest, `Schubert, `checks].any (·.isPrefixOf name)

structure Inputs where
  seen : NameSet := {}
  ext : Array Import := #[]
  queue : Array (Name × ModuleData) := #[]

partial def collect (n : Name) (state : Inputs) : IO Inputs := do
  unless localModule n do throw (IO.userError s!"external root {n}")
  if state.seen.contains n then return state
  let file ← findOLean n
  let server := OLeanLevel.server.adjustFileName file
  let priv := OLeanLevel.private.adjustFileName file
  let files := if ← server.pathExists then #[file, server, priv] else #[file]
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back? | throw (IO.userError s!"missing data {n}")
  unless files.size == (if data.isModule then 3 else 1) do
    throw (IO.userError s!"wrong module parts for {n}")
  let mut st := {state with seen := state.seen.insert n}
  for dep in data.imports do
    if localModule dep.module then
      IO.println s!"requires {n} {dep.module}"
      st ← collect dep.module st
    else if !st.ext.contains dep then
      st := {st with ext := st.ext.push dep}
  return {st with queue := st.queue.push (n, data)}

def check (st : Inputs) : IO Unit := do
  IO.println s!"Project modules {st.queue.size}, external imports {st.ext.size}"
  let (_, imports) ← importModulesCore st.ext |>.run
  let env ← finalizeImport imports st.ext {} 0 false false (isModule := true)
  for n in env.header.moduleNames do
    if localModule n then throw (IO.userError s!"project module in external environment {n}")
  let mut kernel := env.toKernelEnv
  let mut size := 0
  let mut safe := 0
  for (n, data) in st.queue do
    unless data.constNames.size == data.constants.size do
      throw (IO.userError s!"truncated data for {n}")
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for key in data.constNames, ci in data.constants do
      unless key == ci.name do throw (IO.userError s!"mismatched entry in {n}")
      if ci.isAxiom then throw (IO.userError s!"project axiom {key}")
      if cs.contains key then throw (IO.userError s!"repeated entry {key} in {n}")
      unless ci.isUnsafe || ci.isPartial do safe := safe + 1
      cs := cs.insert key ci
    kernel ← kernel.replay cs
    IO.println s!"replayed {n} {cs.size}"
    size := size + cs.size
  IO.println s!"Safe entries {safe}, generated or excluded entries {size - safe}"
  IO.println s!"Passed {st.queue.size} modules with {size} constant entries"

end LRReplay

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw (IO.userError "expected at least one project root")
  let mut st : LRReplay.Inputs := {}
  for arg in args do
    st ← LRReplay.collect arg.toName st
  LRReplay.check st
