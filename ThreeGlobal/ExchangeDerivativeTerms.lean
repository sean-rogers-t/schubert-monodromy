module

public import ThreeGlobal.ExchangeDerivativeRank
public import ThreeGlobal.ExchangeEliminateTerms

/-!
# Symbolic derivative columns

Differentiate before evaluating on the grid. A subterm with no occurrence
of the eliminated variable has an empty derivative expression, so the
product rule omits its summand. All arithmetic in the generated terms
uses integer literals.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open Polynomial
variable {T σ E : Type} [DecidableEq σ] [Field E]

/-- A missing term represents a derivative known to vanish by the absence of `i`. -/
def derivativeTerm? (i : σ) : Term T σ → Option (Term T σ)
  | .lit _ | .par _ => none
  | .var j => if j = i then some 1 else none
  | .plus p q =>
    match derivativeTerm? i p, derivativeTerm? i q with
    | none, v => v
    | u, none => u
    | some u, some v => some (u + v)
  | .times p q =>
    match derivativeTerm? i p, derivativeTerm? i q with
    | none, none => none
    | some u, none => some (u * q)
    | none, some v => some (p * v)
    | some u, some v => some (u * q + p * v)

def derivativeTerm (i : σ) (p : Term T σ) : Term T σ :=
  (derivativeTerm? i p).getD 0

variable (i : σ) (x : T → E) (y : σ → E)

theorem view_derivativeTerm (p : Term T σ) :
    view i x y (derivativeTerm i p) = derivative (view i x y p) := by
  unfold view derivativeTerm
  induction p with
  | lit n =>
    rw [derivativeTerm?,Option.getD_none,Term.eval_zero,Term.eval,
      ← map_intCast (C : E →+* E[X]),derivative_C]
  | par => simp [derivativeTerm?]
  | var j => by_cases e : j = i <;> simp [derivativeTerm?,put,e]
  | plus p q hp hq =>
    rw [derivativeTerm?,Term.eval,derivative_add,← hp,← hq]
    cases derivativeTerm? i p <;> cases derivativeTerm? i q <;> simp
  | times p q hp hq =>
    rw [derivativeTerm?,Term.eval,derivative_mul,← hp,← hq]
    cases derivativeTerm? i p <;> cases derivativeTerm? i q <;> simp

def derivativeTable (f : List (Term T σ)) (d : ℕ) :
    Matrix (Fin (2*d)) (Fin f.length × Fin d) (Term T σ) :=
  Matrix.of fun r ik => Term.lit (Int.ofNat (r.val ^ ik.2.val)) * atNat i r.val (f.get ik.1)

def derivativeTarget (g p : Term T σ) (d : ℕ) (r : Fin (2*d)) : Term T σ :=
  atNat i r.val g * atNat i r.val (derivativeTerm i p)

theorem eval_derivativeTable (f : List (Term T σ)) (d : ℕ) :
    (derivativeTable i f d).map (Term.eval x y) =
      derivativeMatrix d (fun j : Fin f.length => view i x y (f.get j)) := by
  ext r ik
  rw [Matrix.map_apply,derivativeTable,Matrix.of_apply,Term.eval_mul,eval_atNat,
    derivativeMatrix,Matrix.of_apply,eval_view]
  congr 1
  change (((r.val ^ ik.2.val : ℕ) : ℤ) : E) = _
  rw [Int.cast_natCast,Nat.cast_pow]

theorem eval_derivativeTarget (g p : Term T σ) (d : ℕ) (r : Fin (2*d)) :
    Term.eval x y (derivativeTarget i g p d r) =
      derivativeColumn d (view i x y g) (view i x y p) r := by
  rw [derivativeTarget,Term.eval_mul,eval_atNat,eval_atNat,derivativeColumn,
    ← view_derivativeTerm,eval_view,eval_view]

end ThreePlane.Compute.Eliminate
