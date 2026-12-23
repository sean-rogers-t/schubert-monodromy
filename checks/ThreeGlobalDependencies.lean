import ThreeGlobal
import Lean.Util.CollectAxioms

/-! Inspect transitive axiom dependencies for every imported theorem
belonging to a project module. The separate kernel replay checks all
project declarations, including those outside the public interface. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut modules : NameSet := {}
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let src := env.header.moduleNames[idx.toNat]!
    unless ((`ThreeGlobal).isPrefixOf src ||
      (`ThreePlane).isPrefixOf src ||
      (`ThreeCover).isPrefixOf src ||
      (`ThreeFlags).isPrefixOf src ||
      (`ThreeBridge).isPrefixOf src ||
      (`ThreeTest).isPrefixOf src ||
      (`Schubert).isPrefixOf src) do continue
    if info.isAxiom then throwError "Project axiom: {name}"
    unless info.isTheorem do continue
    let deps ← collectAxioms name
    for ax in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency of {name}: {ax}"
    modules := modules.insert src
    n := n + 1
  unless n > 0 do throwError "No project theorems found"
  logInfo m!"Checked dependencies of {n} theorem declarations in {modules.size} project modules."
