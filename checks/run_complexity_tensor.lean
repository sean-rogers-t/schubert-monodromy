import ThreeGlobal.ExchangeComplexityExact
import ThreeGlobal.ExchangeComplexityForecast
import Lean.Compiler.IR.CompilerM

/-!
# Compiled sharing regressions

Check with `lean checks/run_complexity_tensor.lean` in the project environment.
These checks inspect the imported IR for the pinned compiler. They are separate
from the mathematical theorems and can require review after compiler changes.
The relevant bodies use straight-line let bindings ending in a return.
-/

namespace TensorSharing

open Lean.IR
open ThreePlane.Compute.LR ThreePlane.Compute.LR.Product ThreePlane.Compute.LR.Complexity

private def bindings (d : Decl) : List (Arg × Expr) :=
  match d with
  | .fdecl _ _ _ b _ =>
    b.flatten.1.toList.filterMap fun
      | .vdecl x _ e _ => some (.var x, e)
      | _ => none
  | _ => []

private def rhs (d : Decl) (arg : Arg) : Option Expr :=
  (bindings d).findSome? fun (v,e) => if v == arg then some e else none

private def result (d : Decl) : Option Expr := do
  let .fdecl _ _ _ b _ := d | none
  let .ret arg := b.flatten.2 | none
  rhs d arg

/-- The kernel carries a three-argument preparation function. Applying it
creates a thunk and returns the reader partially applied to that thunk.
In the previous implementation the compiler moved the allocation under
two more arguments, creating a new tensor for every nontrivial pair. -/
private def prepared (env : Lean.Environment) (kernel prep build readName : Lean.Name) : Bool := Id.run do
  let some k := findEnvDecl env kernel | return false
  let some (.fap packed #[]) := result k | return false
  let some p := findEnvDecl env packed | return false
  let some (.ctor kind #[step,_]) := result p | return false
  let some (.fap field #[]) := rhs p step | return false
  let some f := findEnvDecl env field | return false
  let some (.pap fn #[]) := result f | return false
  let some d := findEnvDecl env fn | return false
  let some (.pap readerName #[_,_,_,tensor]) := result d | return false
  let some (.fap mk #[_,suspended]) := rhs d tensor | return false
  let some (.pap callback _) := rhs d suspended | return false
  let some lazyBody := findEnvDecl env callback.getPrefix | return false
  let some (.fap evaluate _) := result lazyBody | return false
  return kind.name == ``Packed.Kernel.mk && fn == prep && d.params.size == 3 &&
    readerName == readName ++ `_boxed && mk == ``Thunk.mk && evaluate == build

/-- Both prepared readers must reach the same fold closure. -/
private def beforeFold (env : Lean.Environment) : Bool := Id.run do
  let some d := findEnvDecl env (``Packed.best ++ `_redArg) | return false
  let calls := (bindings d).filterMap fun
    | (v, .ap f #[_,_,a]) => some (v,f,a)
    | _ => none
  let [(u,f,a),(v,g,b)] := calls | return false
  let some (.proj 0 _) := rhs d (.var f) | return false
  let some (.fap mkA _) := rhs d a | return false
  let some (.fap mkB _) := rhs d b | return false
  let some (.fap _ #[_,_,states]) := result d | return false
  let some (.fap _ #[_,allStates,_]) := rhs d states | return false
  let some (.fap fold #[body,_,_]) := rhs d allStates | return false
  let some (.pap _ captures) := rhs d body | return false
  return f == g && a != b && mkA == ``Thunk.mk && mkB == ``Thunk.mk &&
    fold == `List.foldrTR._redArg && captures.contains u && captures.contains v

/-- The public entry computes the length, then passes a closure to dispatch.
The route comparison is inside the six-argument general solver. -/
private def delayed (env : Lean.Environment) : Bool := Id.run do
  let some s := findEnvDecl env ``Joint.solve | return false
  let some (.fap dispatch #[core,_,_,_]) := result s | return false
  let some (.pap next #[_,_,_]) := rhs s core | return false
  let some d := findEnvDecl env ``Joint.delayed | return false
  let some (.fap run #[kernel,_,_,_]) := result d | return false
  let some (.fap pick #[route]) := rhs d kernel | return false
  let some (.fap compare #[_,_,_]) := rhs d route | return false
  return dispatch == ``Score.dispatch && next == ``Joint.delayed ++ `_boxed &&
    d.params.size == 6 && run == ``Packed.fromPartitions && pick == ``Joint.kernel &&
    compare == ``Joint.choose

run_cmd do
  let env ← Lean.getEnv
  unless prepared env ``Atlas.kernel ``Atlas.prep ``Atlas.build ``Atlas.read do
    throwError "Dense tensor preparation changed in compiled IR"
  unless prepared env ``Atlas.Exact.kernel ``Atlas.Exact.prep ``Atlas.Exact.build ``Atlas.read do
    throwError "Exact-height tensor preparation changed in compiled IR"
  unless prepared env ``Atlas.Det.kernel ``Atlas.Det.prep ``Atlas.Det.build ``Atlas.Det.read do
    throwError "Determinant-normalized preparation changed in compiled IR"
  unless beforeFold env do
    throwError "Compiled trial no longer captures both prepared readers before the fold"
  unless delayed env do
    throwError "Compiled route selection changed relative to dispatch"
  Lean.logInfo "Checked three tensor preparations, trial sharing and delayed route selection"

end TensorSharing
