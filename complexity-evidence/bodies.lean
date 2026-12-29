import ThreeGlobal.ExchangeLRAlgorithm
import checks.LRConsumer
import checks.LRCreation
import checks.LRExamples
import checks.LRExtremal
import checks.LRIndependent
import checks.LRLive
import checks.LRMeet
import checks.LRMetric
import checks.LRMonodromy
import checks.LROrbit
import checks.LRPivot
import checks.LRRange
import checks.LRRoutes
import checks.LRTable
import checks.ComplexityConsumer
import checks.ComplexityDyadic
import checks.ComplexityExact
import checks.ComplexityRoutes
import checks.ComplexityScore
import checks.ComplexitySeparation
import checks.ComplexityTensor
import checks.ComplexityTicket
import checks.ComplexityWindows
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

#print axioms ThreePlane.Compute.LR.algorithm_eq
#print axioms ThreePlane.Compute.LR.algorithm_positive
#print axioms ThreePlane.Compute.LR.Orbit.inhabited_iff
#print axioms ThreePlane.Compute.LR.Orbit.support_length_le
#print axioms ThreePlane.Compute.LR.Orbit.hit_iff
#print axioms ThreePlane.Compute.LR.Orbit.fromTwo_cost
#print axioms ThreePlane.Compute.LR.Orbit.report_eq
#print axioms ThreePlane.Compute.LR.Orbit.report_iff
#print axioms ThreePlane.Compute.LR.Orbit.symmetric
#print axioms ThreePlane.Compute.LR.Orbit.levels
#print axioms ThreePlane.Compute.LR.Orbit.rank
#print axioms ThreePlane.Compute.LR.Orbit.bucket
#print axioms ThreePlane.Compute.LR.Product.fromPartitions_iff
#print axioms ThreePlane.Compute.LR.Profiles.criterion
#print axioms ThreePlane.Compute.LR.Positive.nonempty_iff
#print axioms ThreePlane.Compute.LR.Positive.test_iff
#print axioms ThreePlane.Compute.LR.algorithm_degree
#print axioms ThreePlane.Compute.LR.bounded_core
#print axioms ThreePlane.Compute.LR.adaptive_charge
#print axioms ThreePlane.Compute.LR.Fast.Cost.charge_le
#print axioms ThreePlane.Compute.LR.Signed.adaptive_size
#print axioms ThreePlane.Compute.LR.Signed.grouped_prefix_size
#print axioms ThreePlane.Compute.LR.Product.transitionWithCost_spec
#print axioms ThreePlane.Compute.LR.bounded_algorithm_shifted
#print axioms ThreePlane.Compute.LR.Fast.Cost.allRounds_shifted
#print axioms ThreePlane.Compute.LR.Fast.Cost.shifted_le_tight
#print axioms ThreePlane.Compute.LR.Fast.candidates_shifted
#print axioms ThreePlane.Compute.LR.Trace.charge_le_shifted
#print axioms ThreePlane.Compute.LR.Trace.combined
#print axioms ThreePlane.Compute.LR.Trace.candidates_le
#print axioms ThreePlane.Compute.LR.Pivot.split_bits
#print axioms ThreePlane.Compute.LR.Pivot.grouped_bits
#print axioms ThreePlane.Compute.LR.Pivot.weight
#print axioms ThreePlane.Compute.LR.Pivot.count_active
#print axioms ThreePlane.Compute.LR.Pivot.chamber
#print axioms ThreePlane.Compute.LR.Pivot.upper
#print axioms ThreePlane.Compute.LR.Pivot.sharp
#print axioms ThreePlane.Compute.LR.Pivot.expand
#print axioms ThreePlane.Compute.LR.Pivot.solve_eq
#print axioms ThreePlane.Compute.LR.Pivot.simultaneous
#print axioms ThreePlane.Compute.LR.Pivot.active_bound
#print axioms ThreePlane.Compute.LR.Pivot.positive
#print axioms ThreePlane.Compute.LR.Pivot.bounded
#print axioms ThreePlane.Compute.LR.Pivot.total_le
#print axioms ThreePlane.Compute.LR.Pivot.algorithm_eq
#print axioms ThreePlane.Compute.LR.Live.width_le_slack
#print axioms ThreePlane.Compute.LR.Orbit.fromTwoStats_eq
#print axioms ThreePlane.Compute.LR.bounded_algorithm
#print axioms ThreePlane.Compute.LR.Trace.rows
#print axioms ThreePlane.Compute.LR.Trace.columns
#print axioms ThreePlane.Compute.LR.Fast.Cost.allRounds_tight
#print axioms ThreePlane.Compute.LR.Fast.Cost.polynomial_le
#print axioms ThreePlane.Compute.LR.algorithm_rows
#print axioms ThreePlane.Compute.LR.algorithm_columns
#print axioms ThreePlane.Compute.LR.algorithm_parameters
#print axioms ThreePlane.Compute.LR.algorithm_invalid
#print axioms ThreePlane.Compute.LR.Plan.solve_eq
#print axioms ThreePlane.Compute.LR.Plan.charge_eq
#print axioms ThreePlane.Compute.LR.Plan.output_bits
#print axioms ThreePlane.Compute.LR.Plan.square
#print axioms ThreePlane.Compute.LR.Live.capped_eq
#print axioms ThreePlane.Compute.LR.Live.threshold_eq
#print axioms ThreePlane.Compute.LR.Live.measured_eq
#print axioms ThreePlane.Compute.LR.Signed.MITM.meet_eq
#print axioms ThreePlane.Compute.LR.Signed.MITM.meet_prefix_bits
#print axioms ThreePlane.Compute.LR.Margins.metric
#print axioms ThreePlane.Compute.LR.Product.Magnitude.partial_sum_bits
#print axioms ThreePlane.Compute.LR.Product.Magnitude.degree_bits
#print axioms ThreePlane.Compute.LR.Product.Create.cancellation
#print axioms ThreePlane.Compute.LR.Product.Create.creation
#print axioms ThreePlane.Compute.LR.Product.Create.degreeWithCost_spec
#print axioms ThreePlane.Compute.LR.Product.Create.signed_partial_bits
#print axioms ThreePlane.Compute.LR.Product.Range.prev_idxOf_lt
#print axioms ThreePlane.Compute.LR.Product.Range.zeta_eq
#print axioms ThreePlane.Compute.LR.Product.Range.values_le_width
#print axioms ThreePlane.Compute.LR.Product.Range.query_eq
#print axioms ThreePlane.Compute.LR.Product.Range.queryWithCost_total
#print axioms ThreePlane.Compute.LR.Product.Range.prepare_eq
#print axioms ThreePlane.Compute.LR.Product.Range.paired_eq
#print axioms ThreePlane.Compute.LR.Product.Range.charge_le
#print axioms ThreePlane.Compute.LR.Product.Hybrid.coefficient_correct
#print axioms ThreePlane.Compute.LR.Product.Hybrid.degreeWithCost_spec
#print axioms ThreePlane.Compute.LR.Product.Hybrid.transitionWithCost_spec
#print axioms ThreePlane.Compute.LR.Product.Hybrid.additions_min
#print axioms ThreePlane.Compute.LR.Product.Hybrid.ceiling_batched
#print axioms ThreePlane.Compute.LR.Product.Hybrid.degree_batched

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let base := env.checked.get
  let roots := [`checks,`ThreeGlobal,`ThreePlane,`ThreeCover,`ThreeFlags,`ThreeBridge,`ThreeTest,`Schubert]
  let mut raw : NameSet := {}
  let mut owner : NameSet := {}
  let mut bodies : Std.HashMap Name ConstantInfo := {}
  let mut todo : Array Name := #[]
  for src in env.header.moduleNames, data in env.header.moduleData do
    unless roots.any (·.isPrefixOf src) do continue
    logInfo m!"Included {src}"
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
