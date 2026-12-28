module

public import ThreeGlobal.ExchangeCodes
public import ThreeGlobal.ExchangeFormula
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Testing a prescribed rational section

A tuple of polynomials in the free parameters is one possible witness
of a lower bound. Failure of this test carries no negative information.
-/
@[expose] public section
namespace ThreePlane.Compute
variable {T σ E : Type} [DecidableEq T]

def QF.check (y : σ → Raw T ℤ) : QF T σ → Bool
  | truth => true
  | falsity => false
  | eq0 f => Raw.equal integers (f.run (Raw.ops integers T) (Raw.var integers) y) []
  | ne0 f => !(Raw.equal integers (f.run (Raw.ops integers T) (Raw.var integers) y) [])
  | and p q => p.check y && q.check y
  | or p q => p.check y || q.check y

variable [Field E] (x : T → E) (h : AlgebraicIndependent ℤ x)

noncomputable def point (y : σ → Raw T ℤ) (i : σ) : E :=
  MvPolynomial.aeval x (Raw.read id (y i))

omit [DecidableEq T] in
theorem eval_param (i : T) :
    MvPolynomial.aeval x (Raw.read id (Raw.var integers i)) = x i := by
  rw [Raw.read_var integers_model, MvPolynomial.aeval_X]

theorem eval_run (y : σ → Raw T ℤ) (f : Term T σ) :
    MvPolynomial.aeval x
        (Raw.read id (f.run (Raw.ops integers T) (Raw.var integers) y)) =
      f.eval x (point x y) := by
  induction f <;> simp only [Term.run,Term.eval,(Raw.model integers_model).num,
    (Raw.model integers_model).mul,(Raw.model integers_model).add,
    eval_param, map_intCast, map_add, map_mul, *]
  rfl

include h in
theorem QF.check_iff (p : QF T σ) (y : σ → Raw T ℤ) :
    p.check y = true ↔ Holds x (point x y) p := by
  have atom (f : Term T σ) :
      Raw.equal integers (f.run (Raw.ops integers T) (Raw.var integers) y) [] = true ↔
        f.eval x (point x y) = 0 := by
    rw [← eval_run, ← map_zero (MvPolynomial.aeval (R := ℤ) x), h.eq_iff]
    exact (Raw.model integers_model).eq _ []
  induction p <;> simp only [check,Holds,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true,ne_eq, *]
  simp

end ThreePlane.Compute
