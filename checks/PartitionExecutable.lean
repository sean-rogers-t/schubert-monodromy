import ThreeGlobal.ExchangeResolventAction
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
  ``ThreePlane.Compute.classify, ``accelerated, ``statistics, ``classifyOpposite, ``oppositeProbe,
  ``Algorithm.byPackets, ``Algorithm.Extension.fast, ``Algorithm.Extension.normalized,
  ``Algorithm.Extension.encode, ``Row.fromDegree,
  ``Jacobian.classifyScreened, ``Jacobian.inspect, ``Jacobian.report, ``Jacobian.rowFull,
  ``Row.proveDegree, ``Row.DegreeProof.verify, ``Row.DegreeProof.result,
  ``Row.DegreeProof.distances, ``Row.DegreeProof.histogram,
  ``Row.generate, ``Row.Certificate.verify, ``Row.Certificate.result, ``Row.readRow,
  ``Code.checkYes, ``Code.checkNo, ``Code.solve, ``Code.inspect, ``Code.probe,
  ``QF.solve, ``QF.quickSolve, ``Search.scan, ``Search.race,
  ``ThreePlane.Compute.validate, ``ThreePlane.Compute.compute, ``ThreePlane.Compute.count,
  ``ThreePlane.Compute.atLeast, ``ThreePlane.Compute.pairFormula,
  ``Wreath.decodePairs, ``Wreath.decodeCounts, ``Wreath.pairValencies, ``Algorithm.orient,
  ``Jacobian.full, ``Row.degree,
  -- Practical and simplification entry points
  ``byPartitions, ``ThreePlane.Compute.finish, ``rowProbe, ``pieriProbe, ``fourProbe,
  ``classifyPieri, ``ThreePlane.Compute.residual, ``Simplify.fast, ``Simplify.accelerate, ``Simplify.run,
  -- Explicit bounded elimination
  ``Eliminate.classifyBounded, ``Eliminate.measuredRaw, ``Eliminate.boundAnswer,
  ``Eliminate.measured, ``Eliminate.threshold, ``Eliminate.binary, ``Eliminate.decideFormula,
  ``ThreePlane.Compute.Normal.ceiling,
  -- Simultaneous configurations, truncated alphabets and adaptive recovery
  ``LocalTests.feasible, ``LocalTests.adjacent, ``LocalTests.apart, ``LocalTests.boundary,
  ``LocalTests.cliqueSize, ``LocalTests.byCliques, ``LocalTests.withLimit, ``LocalTests.byWindow,
  ``LocalTests.survey, ``LocalTests.window, ``LocalTests.signature, ``LocalTests.symbols,
  ``Wreath.Local.fits, ``Wreath.Local.letters, ``Wreath.Local.parse, ``Wreath.Local.recover,
  ``Wreath.Local.neededArity, ``Wreath.Local.full, ``Wreath.Local.read,
  ``ThreePlane.Compute.Star.byStars, ``Eliminate.double,
  -- Exact degree-dependent bound
  ``Wreath.Local.degreeLimit, ``Wreath.Local.repair, ``Wreath.Local.decodeView,
  ``LocalTests.byDegreeWindow, ``LocalTests.observeAt, ``LocalTests.withDegree,
  -- Finite affine counting with a single tuple or pair
  ``Code.rootCount, ``Code.sieve, ``Code.removeRoots, ``Code.Cut.read, ``Code.Cut.result,
  ``ThreePlane.Compute.Normal.singleModel, ``ThreePlane.Compute.Normal.pairModel,
  ``Separate.trials, ``Separate.linear, ``Separate.genericLinear,
  ``Scalar.countLine, ``Scalar.countValues, ``Scalar.count, ``Scalar.genericCount,
  ``Scalar.cellCount, ``Scalar.binCount, ``Scalar.byProjection, ``Scalar.byScalar,
  ``Scalar.cardinality, ``Scalar.rootBin, ``Scalar.rootDegree, ``Scalar.byRootSets,
  -- Sparse arithmetic, finite images and univariate Schubert equation
  ``Code.Normal.norm, ``Code.Compact.gcd, ``Code.Compact.quot, ``Code.Compact.minus,
  ``Code.Compact.evaluate, ``Code.Compact.proportional, ``Code.Compact.inter,
  ``Code.Compact.read, ``Code.Compact.result, ``Code.Compact.equation,
  ``Scalar.compact, ``Scalar.compactBin, ``Scalar.byCompact, ``Resolvent.atSlope,
  ``Resolvent.seek, ``Resolvent.slope, ``Resolvent.polynomial, ``Resolvent.schubert,
  ``Resolvent.fromPartitions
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
  logInfo m!"Checked {entries.size} executable definitions and {controls.size} negative controls"

end PartitionExecutable
