import ThreeGlobal.ExchangeComplexity
import ThreeGlobal.ExchangeLRAlgorithm
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.NoncomputableAttr
import Lean.Compiler.CSimpAttr
import Lean.Compiler.IR.CompilerM
import Lean.Util.FoldConsts
import Lean.Meta.Constructions.CtorIdx
import Lean.Compiler.Old
import Lean.Elab.PreDefinition.PartialFixpoint.Eqns

/-!
Check that the listed public entry points are safe, total Lean definitions
with executable IR. Traverse both the project-owned kernel constants in their
types and bodies and all statically named project IR calls after proof erasure.
The latter includes closures, join points, case alternatives and compiler helpers.
Noncomputable specifications are allowed in the former traversal only.

This diagnostic trusts the imported library, compiler and interpreter. It does
not prove their correctness, nor inspect arbitrary callbacks at runtime.
It complements the separate theorem dependency and kernel replay checks.
-/

open Lean

namespace PartitionExecutable
open ThreePlane.Compute ThreePlane.Exchange

/- Keep all advertised entry points here. Name quotations must resolve at compile time. -/
private def entries : Array Name := #[
  ``ThreePlane.Compute.LR.table,
  ``ThreePlane.Compute.LR.coeff,
  ``ThreePlane.Compute.LR.count,
  ``ThreePlane.Compute.LR.window,
  ``ThreePlane.Compute.LR.read,
  ``ThreePlane.Compute.LR.entry,
  ``ThreePlane.Compute.LR.scan,
  ``ThreePlane.Compute.LR.fastTable,
  ``ThreePlane.Compute.LR.fastCount,
  ``ThreePlane.Compute.LR.terms,
  ``ThreePlane.Compute.LR.meteredTable,
  ``ThreePlane.Compute.LR.rowWeights,
  ``ThreePlane.Compute.LR.colWeights,
  ``ThreePlane.Compute.LR.solveRows,
  ``ThreePlane.Compute.LR.solveCols,
  ``ThreePlane.Compute.LR.probe,
  ``ThreePlane.Compute.LR.finish,
  ``ThreePlane.Compute.LR.byPartitions,
  ``ThreePlane.Compute.LR.Trace.candidates,
  ``ThreePlane.Compute.LR.Trace.candidateFactor,
  ``ThreePlane.Compute.LR.Trace.emitted,
  ``ThreePlane.Compute.LR.Trace.emittedCore,
  ``ThreePlane.Compute.LR.Trace.sideFactor,
  ``ThreePlane.Compute.LR.Trace.shiftedBound,
  ``ThreePlane.Compute.LR.Fast.Cost.shiftedEnvelope,
  ``ThreePlane.Compute.LR.Orbit.fromTwoStats,
  ``ThreePlane.Compute.LR.Pivot.algorithm,
  ``ThreePlane.Compute.LR.Pivot.peak,
  ``ThreePlane.Compute.LR.Pivot.active,
  ``ThreePlane.Compute.LR.Pivot.smallGaps,
  ``ThreePlane.Compute.LR.Pivot.slack,
  ``ThreePlane.Compute.LR.Pivot.tail,
  ``ThreePlane.Compute.LR.Pivot.solve,
  ``ThreePlane.Compute.LR.Pivot.choose,
  ``ThreePlane.Compute.LR.Pivot.evaluate,
  ``ThreePlane.Compute.LR.Pivot.charge,
  ``ThreePlane.Compute.LR.Orbit.report,
  ``ThreePlane.Compute.LR.Orbit.hit,
  ``ThreePlane.Compute.LR.Orbit.hasPoint,
  ``ThreePlane.Compute.LR.Orbit.inhabited,
  ``ThreePlane.Compute.LR.Orbit.raw,
  ``ThreePlane.Compute.LR.Orbit.values,
  ``ThreePlane.Compute.LR.Orbit.fromTwo,
  ``ThreePlane.Compute.LR.Orbit.support,
  ``ThreePlane.Compute.LR.Orbit.reaches,
  ``ThreePlane.Compute.LR.Product.ofRows,
  ``ThreePlane.Compute.LR.Product.dual,
  ``ThreePlane.Compute.LR.Product.update,
  ``ThreePlane.Compute.LR.Product.parts,
  ``ThreePlane.Compute.LR.Product.plan,
  ``ThreePlane.Compute.LR.Product.graded,
  ``ThreePlane.Compute.LR.Product.schedule,
  ``ThreePlane.Compute.LR.Product.record,
  ``ThreePlane.Compute.LR.Product.multiply,
  ``ThreePlane.Compute.LR.Product.unitState,
  ``ThreePlane.Compute.LR.Product.seed,
  ``ThreePlane.Compute.LR.Product.arrange,
  ``ThreePlane.Compute.LR.Product.accumulate,
  ``ThreePlane.Compute.LR.Product.run,
  ``ThreePlane.Compute.LR.Product.coefficient,
  ``ThreePlane.Compute.LR.Product.degree,
  ``ThreePlane.Compute.LR.Product.ofShape,
  ``ThreePlane.Compute.LR.Product.fromPartitions,
  ``ThreePlane.Compute.LR.Saturate.degree,
  ``ThreePlane.Compute.LR.Engine.mixed,
  ``ThreePlane.Compute.LR.Engine.jump,
  ``ThreePlane.Compute.LR.Engine.reduce,
  ``ThreePlane.Compute.LR.Engine.run,
  ``ThreePlane.Compute.LR.Engine.levels,
  ``ThreePlane.Compute.LR.Engine.solve,
  ``ThreePlane.Compute.LR.Engine.fromPartitions,
  ``ThreePlane.Compute.LR.Positive.parts,
  ``ThreePlane.Compute.LR.Positive.test,
  ``ThreePlane.Compute.LR.Pure.meet,
  ``ThreePlane.Compute.LR.Pure.lower,
  ``ThreePlane.Compute.LR.Pure.upper,
  ``ThreePlane.Compute.LR.Pure.steps,
  ``ThreePlane.Compute.LR.Pure.jacobian,
  ``ThreePlane.Compute.LR.Pure.fromPartitions,
  ``ThreePlane.Compute.LR.Repeat.fromPartitions,
  ``ThreePlane.Compute.LR.Product.transition,
  ``ThreePlane.Compute.LR.Product.index,
  ``ThreePlane.Compute.LR.Product.transitionAt,
  ``ThreePlane.Compute.LR.Product.transitionWithCost,
  ``ThreePlane.Compute.LR.Product.transitionAdditions,
  ``ThreePlane.Compute.LR.Product.degreeAdditions,
  ``ThreePlane.Compute.LR.Certificate.early,
  ``ThreePlane.Compute.LR.DP.compute,
  ``ThreePlane.Compute.LR.DP.compact,
  ``ThreePlane.Compute.LR.DP.advance,
  ``ThreePlane.Compute.LR.DP.pick,
  ``ThreePlane.Compute.LR.DP.Task.select,
  ``ThreePlane.Compute.LR.DP.capped,
  ``ThreePlane.Compute.LR.DP.fromPartitions,
  ``ThreePlane.Compute.LR.DP.armNodes,
  ``ThreePlane.Compute.LR.DP.candidates,
  ``ThreePlane.Compute.LR.Choices.arm,
  ``ThreePlane.Compute.LR.Fast.step,
  ``ThreePlane.Compute.LR.Fast.memo,
  ``ThreePlane.Compute.LR.Fast.best,
  ``ThreePlane.Compute.LR.Fast.select,
  ``ThreePlane.Compute.LR.Fast.count,
  ``ThreePlane.Compute.LR.Fast.reduce,
  ``ThreePlane.Compute.LR.Fast.run,
  ``ThreePlane.Compute.LR.Fast.solve,
  ``ThreePlane.Compute.LR.Fast.fromPartitions,
  ``ThreePlane.Compute.LR.Fast.Cost.polynomial,
  ``ThreePlane.Compute.LR.Signed.diff,
  ``ThreePlane.Compute.LR.Signed.kernel,
  ``ThreePlane.Compute.LR.Signed.direct,
  ``ThreePlane.Compute.LR.Signed.binomial,
  ``ThreePlane.Compute.LR.Signed.work,
  ``ThreePlane.Compute.LR.Signed.grouped,
  ``ThreePlane.Compute.LR.Signed.metered,
  ``ThreePlane.Compute.LR.Signed.charge,
  ``ThreePlane.Compute.LR.Signed.adaptive,
  ``ThreePlane.Compute.LR.Plan.route,
  ``ThreePlane.Compute.LR.Plan.byRoute,
  ``ThreePlane.Compute.LR.Plan.solve,
  ``ThreePlane.Compute.LR.Plan.charge,
  ``ThreePlane.Compute.LR.Live.solve,
  ``ThreePlane.Compute.LR.Live.width,
  ``ThreePlane.Compute.LR.Live.charge,
  ``ThreePlane.Compute.LR.Live.limited,
  ``ThreePlane.Compute.LR.Live.capped,
  ``ThreePlane.Compute.LR.Live.trial,
  ``ThreePlane.Compute.LR.Live.threshold,
  ``ThreePlane.Compute.LR.Signed.MITM.events,
  ``ThreePlane.Compute.LR.Signed.MITM.halves,
  ``ThreePlane.Compute.LR.Signed.MITM.traffic,
  ``ThreePlane.Compute.LR.Signed.MITM.evaluate,
  ``ThreePlane.Compute.LR.Signed.MITM.sweep,
  ``ThreePlane.Compute.LR.Signed.MITM.atCenter,
  ``ThreePlane.Compute.LR.Signed.MITM.meet,
  ``ThreePlane.Compute.LR.Signed.MITM.adaptive,
  ``ThreePlane.Compute.LR.Margins.weights,
  ``ThreePlane.Compute.LR.Margins.extract,
  ``ThreePlane.Compute.LR.Margins.labels,
  ``ThreePlane.Compute.LR.Product.Create.choices,
  ``ThreePlane.Compute.LR.Product.Create.children,
  ``ThreePlane.Compute.LR.Product.Create.create,
  ``ThreePlane.Compute.LR.Product.Create.coefficient,
  ``ThreePlane.Compute.LR.Product.Create.degree,
  ``ThreePlane.Compute.LR.Product.Create.degreeCharge,
  ``ThreePlane.Compute.LR.Product.Create.degreeWithCost,
  ``ThreePlane.Compute.LR.Product.Range.prev,
  ``ThreePlane.Compute.LR.Product.Range.zeta,
  ``ThreePlane.Compute.LR.Product.Range.query,
  ``ThreePlane.Compute.LR.Product.Range.queryWithCost,
  ``ThreePlane.Compute.LR.Product.Range.prepare,
  ``ThreePlane.Compute.LR.Product.Range.paired,
  ``ThreePlane.Compute.LR.Product.Range.charge,
  ``ThreePlane.Compute.LR.Product.Range.multiply,
  ``ThreePlane.Compute.LR.Product.Hybrid.height,
  ``ThreePlane.Compute.LR.Product.Hybrid.multiply,
  ``ThreePlane.Compute.LR.Product.Hybrid.coefficient,
  ``ThreePlane.Compute.LR.Product.Hybrid.degree,
  ``ThreePlane.Compute.LR.Product.Hybrid.oriented,
  ``ThreePlane.Compute.LR.Product.Hybrid.additions,
  ``ThreePlane.Compute.LR.Product.Hybrid.degreeWithCost,
  ``ThreePlane.Compute.LR.Product.Hybrid.transitionWithCost,
  ``ThreePlane.Compute.LR.Product.Hybrid.transitionAdditions,
  ``ThreePlane.Compute.LR.Product.Hybrid.degreeAdditions,
  ``ThreePlane.Compute.LR.Product.Hybrid.ceiling,
  ``ThreePlane.Compute.LR.Trace.main,
  ``ThreePlane.Compute.LR.Trace.wrap,
  ``ThreePlane.Compute.LR.Trace.fallback,
  ``ThreePlane.Compute.LR.Trace.simplify,
  ``ThreePlane.Compute.LR.Trace.bound,
  ``ThreePlane.Compute.LR.Fast.Cost.envelope,
  ``ThreePlane.Compute.LR.Fast.Cost.tight,
  ``ThreePlane.Compute.LR.small,
  ``ThreePlane.Compute.LR.terminal,
  ``ThreePlane.Compute.LR.orient,
  ``ThreePlane.Compute.LR.algorithm,
  ``ThreePlane.Exchange.Algorithm.Joint.pair,
  ``ThreePlane.Exchange.Algorithm.Joint.nested,
  ``ThreePlane.Exchange.Algorithm.Joint.distinct,
  ``ThreePlane.Exchange.Algorithm.Joint.meetRank,
  ``ThreePlane.Exchange.Algorithm.Joint.lowerRank,
  ``ThreePlane.Exchange.Algorithm.Joint.upperRank,
  ``ThreePlane.Exchange.Algorithm.Joint.Fast.search,
  ``ThreePlane.Exchange.Algorithm.Joint.Fast.meetRank,
  ``ThreePlane.Exchange.Algorithm.Joint.Fast.lowerRank,
  ``ThreePlane.Exchange.Algorithm.Joint.Fast.upperRank,
  ``ThreePlane.Compute.LR.Complexity.Joint.solve,
  ``ThreePlane.Compute.LR.Complexity.Joint.choose,
  ``ThreePlane.Compute.LR.Complexity.Joint.forecast,
  ``ThreePlane.Compute.LR.Complexity.Screen.solve,
  ``ThreePlane.Compute.LR.Separation.Saving.check,
  ``ThreePlane.Compute.LR.Separation.strengthened,
  ``ThreePlane.Compute.LR.Separation.assisted,
  ``ThreePlane.Compute.LR.Separation.greedy,
  ``ThreePlane.Compute.LR.Separation.quick,
  ``ThreePlane.Compute.LR.Separation.floors,
  ``ThreePlane.Compute.LR.Separation.bestCuts,
  ``ThreePlane.Compute.LR.Product.Atlas.Det.prep,
  ``ThreePlane.Compute.LR.Product.Atlas.Det.build,
  ``ThreePlane.Compute.LR.Packed.algorithm,
  ``ThreePlane.Compute.LR.Packed.fromPartitions,
  ``ThreePlane.Compute.LR.Packed.best,
  ``ThreePlane.Compute.LR.Product.Atlas.Exact.prep,
  ``ThreePlane.Compute.LR.Product.Atlas.Exact.build,
  ``ThreePlane.Compute.LR.Product.Atlas.build,
  ``ThreePlane.Compute.LR.Product.Dyadic.transitionWithCost,
  ``ThreePlane.Compute.LR.Product.Dyadic.degreeWithCost,
  ``ThreePlane.Compute.LR.Score.Dyadic.algorithm,
  ``ThreePlane.Compute.LR.Score.algorithm
]

private def project (src : Name) : Bool :=
  [`ThreeGlobal, `ThreePlane, `ThreeCover, `ThreeFlags, `ThreeBridge, `ThreeTest,
   `Schubert].any (·.isPrefixOf src)

private def owner? (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  env.header.moduleNames[i.toNat]?

/-- No project-owned implementation override. The proof dependency check
also visits theorems and erased proof arguments, so this part allows
noncomputable specifications and type formers. -/
private def flag? (env : Environment) (n : Name) : Option String := Id.run do
  if (Elab.PartialFixpoint.eqnInfoExt.find? env n).isSome then return some "partial fixpoint"
  if isExtern env n then return some "extern"
  if (getInitFnNameFor? env n).isSome then return some "initializer"
  if ((Compiler.CSimp.ext.getState env).map.find? n).isSome then return some "csimp rewrite"
  if (Compiler.getImplementedBy? env n).isSome then return some "implemented_by"
  return none

/-- Lean automatically generates an implemented_by optimization for T.ctorIdx.
Allow only that shape in the kernel dependency traversal. The exported roots
and named calls in their IR receive no such exemption. -/
private def generatedTag (env : Environment) (n : Name) : Bool := Id.run do
  let some info := isCtorIdxCore? env n | return false
  let some u := Compiler.getImplementedBy? env n | return false
  unless info.numCtors > 1 && u == Name.str n "_impl" &&
      owner? env u == owner? env n && owner? env info.name == owner? env n do return false
  let some (.defnInfo d) := env.find? u | return false
  let some (.defnInfo c) := env.find? n | return false
  unless c.type == d.type && c.levelParams == d.levelParams &&
      (ConstantInfo.defnInfo d).isUnsafe && (flag? env u).isNone do return false
  let mut value := d.value
  for _ in [:(info.numParams + info.numIndices + 1)] do
    let .lam _ _ b _ := value | return false
    value := b
  let .app (.app (.const op _) ty) (.bvar 0) := value | return false
  return op == ``getObjTagNat && ty.getAppFn.isConstOf info.name

private def checkRoot (env : Environment) (n : Name) : Except String Unit := do
  let some c := env.find? n | throw "missing declaration"
  if c.isUnsafe then throw "unsafe"
  if c.isPartial then throw "partial"
  if let some msg := flag? env n then throw msg
  let .defnInfo _ := c | throw "not a definition"
  if isNoncomputable env n then throw "noncomputable"
  if isMarkedMeta env n then throw "meta"
  let some (.fdecl (body := body) (info := info) ..) := IR.findEnvDecl env n |
    throw "missing executable IR"
  if let .unreachable := body then throw "dummy IR"
  if info.sorryDep?.isSome then throw "compiled sorry dependency"

/-- Exercise the refusal paths on existing declarations, with no synthetic axioms. -/
private def controls : Array (Name × String) := #[
  (``Code.readU, "noncomputable"),
  (``ThreePlane.Compute.classify_positive, "not a definition"),
  (``Nat.add, "extern"),
  -- partial def compiles to an opaque wrapper and a partial _unsafe_rec.
  (``Lean.Expr.getForallArity, "not a definition"),
  (Compiler.mkUnsafeRecName ``Lean.Expr.getForallArity, "partial"),
  (``Lean.Expr.foldConsts, "implemented_by"),
  (``Lean.Expr.FoldConstsImpl.foldUnsafe, "unsafe"),
  (``ThreePlane.Compute.Answer.ctorIdx, "implemented_by")
]

/-- Named references in the compiler IR after erasure, including closures. -/
private def calls (body : IR.FnBody) : Array Name := Id.run do
  let mut todo := #[body]
  let mut refs : Array Name := #[]
  while let some b := todo.back? do
    todo := todo.pop
    match b with
    | .vdecl _ _ e k =>
      match e with
      | .fap f _ | .pap f _ => refs := refs.push f
      | _ => pure ()
      todo := todo.push k
    | .jdecl _ _ v k => todo := (todo.push v).push k
    | .case _ _ _ alts => for a in alts do todo := todo.push a.body
    | _ => unless b.isTerminal do todo := todo.push b.body
  return refs

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let ker := env.checked.get
  if entries.isEmpty then throwError "No entry points supplied"
  for (n, expected) in controls do
    match checkRoot env n with
    | .error reason =>
      unless reason == expected do throwError "Control {n}: {reason} instead of {expected}"
    | .ok _ => throwError "Failed to reject control {n}"
  let mut roots : NameSet := {}
  for n in entries do
    if roots.contains n then throwError "Duplicate root {n}"
    roots := roots.insert n
    let some src := owner? env n | throwError "Missing owner for {n}"
    unless project src do throwError "Entry from external source {src}: {n}"
    if let .error m := checkRoot env n then throwError "{n}: {m}"
  logInfo m!"Executable roots {entries.size}: {entries}"
  let mut todo := entries
  let mut seen : NameSet := {}
  let mut proofOnly : NameSet := {}
  let mut tags : NameSet := {}
  let mut libraries : NameSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    let some src := owner? env n | throwError "No owner for dependency {n}"
    unless project src do
      let some ci := ker.find? n | throwError "Missing library declaration {n}"
      if ci.isAxiom && !([``propext, ``Quot.sound, ``Classical.choice].contains n) then
        throwError "Unexpected axiom at project boundary {n}"
      libraries := libraries.insert src.getRoot
      continue
    seen := seen.insert n
    let some ci := ker.find? n | throwError "Missing dependency {n}"
    if let .opaqueInfo _ := ci then throwError "Opaque project dependency {n}"
    if ci.isUnsafe || ci.isPartial || ci.isAxiom then throwError "Unsafe, partial or axiom {n}"
    if let some msg := flag? env n then
      unless msg == "implemented_by" && generatedTag env n do throwError "{n}: {msg}"
      tags := tags.insert n
    if isNoncomputable env n then proofOnly := proofOnly.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  logInfo m!"Kernel dependencies in project {seen.size}, noncomputable {proofOnly.size}"

  logInfo m!"Generated constructor tags {tags.size}: {tags.toList}"
  let mut irTodo := entries
  let mut live : NameSet := {}
  let mut ext : NameSet := {}
  let mut aux : NameSet := {}
  let mut unreachableAux : NameSet := {}
  while let some n := irTodo.back? do
    irTodo := irTodo.pop
    if live.contains n || ext.contains n then continue
    let some src := owner? env n | throwError "No owner for IR reference {n}"
    unless project src do
      libraries := libraries.insert src.getRoot
      ext := ext.insert n
      continue
    live := live.insert n
    if let some msg := flag? env n then throwError "IR {n}: {msg}"
    if isNoncomputable env n then throwError "Runtime reference to noncomputable {n}"
    if let some c := ker.find? n then
      if let .opaqueInfo _ := c then throwError "Opaque runtime dependency {n}"
      if c.isUnsafe || c.isPartial || c.isAxiom then throwError "Untrusted runtime {n}"
    else aux := aux.insert n
    let some d := IR.findEnvDecl env n | throwError "Missing IR for {n}"
    let .fdecl (body := b) (info := info) .. := d | throwError "Project IR extern {n}"
    if info.sorryDep?.isSome then throwError "Compiled sorry dependency {n}"
    -- Compiler auxiliaries can represent valid eliminations from Empty,
    -- e.g. the last argument to Expr.run in Jacobian.rowFull.
    if let .unreachable := b then
      unless aux.contains n do throwError "Dummy IR for project constant {n}"
      unreachableAux := unreachableAux.insert n
    for f in calls b do
      unless live.contains f || ext.contains f do irTodo := irTodo.push f
  logInfo m!"IR dependencies in project {live.size}, helpers {aux.size}, external {ext.size}"
  logInfo m!"Generated unreachable helpers {unreachableAux.size}: {unreachableAux.toList}"
  logInfo m!"Library roots {libraries.toList}"
  for lib in libraries do
    unless [`Init, `Std, `Lean, `Batteries, `Mathlib].contains lib do
      throwError "Unexpected library at audit boundary {lib}"

  let mut todoLR := #[``ThreePlane.Compute.LR.Complexity.Joint.solve,``ThreePlane.Compute.LR.Complexity.Screen.solve,
    ``ThreePlane.Compute.LR.Separation.strengthened,``ThreePlane.Compute.LR.algorithm,
    ``ThreePlane.Compute.LR.Pivot.algorithm, ``ThreePlane.Compute.LR.Orbit.report]
  let mut reached : NameSet := {}
  let mut sources : NameSet := {}
  while let some n := todoLR.back? do
    todoLR := todoLR.pop
    if reached.contains n then continue
    let some src := owner? env n | throwError "No module for solver call {n}"
    unless project src do continue
    reached := reached.insert n
    sources := sources.insert src
    unless live.contains n do throwError "Unaudited solver call {n}"
    let bad := [`ThreePlane.Compute.classify, `ThreePlane.Compute.residual,
      `ThreePlane.Compute.byPartitions, `ThreePlane.Compute.LR.byPartitions,
      `ThreePlane.Compute.compute, `ThreePlane.Compute.QF, `ThreePlane.Compute.Eliminate,
      `ThreePlane.Compute.Jacobian, `ThreePlane.Compute.Code, `ThreePlane.Compute.Search,
      `ThreePlane.Exchange.Algorithm.degree, `ThreePlane.Exchange.Algorithm.classify,
      `ThreePlane.Exchange.Algorithm.Joint.pair, `ThreePlane.Exchange.Algorithm.Joint.nested]
    if bad.any (·.isPrefixOf n) then throwError "Unexpected old solver call {n}"
    if ["ExchangeJacobian", "ExchangeQF", "ExchangeEliminate", "ExchangeResolvent"].any
        (fun stem => src.toString.startsWith ("ThreeGlobal." ++ stem)) then
      throwError "Unexpected old solver module {src}"
    let some (.fdecl (body := body) ..) := IR.findEnvDecl env n |
      throwError "No solver code for {n}"
    for dep in calls body do todoLR := todoLR.push dep
  logInfo m!"Solver IR modules {sources.size}: {sources.toList}"
  logInfo m!"Solver IR checked {reached.size} named project calls"
  logInfo m!"Checked {entries.size} executable definitions and {controls.size} negative controls"

end PartitionExecutable
