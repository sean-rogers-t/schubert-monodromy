module

public import ThreeGlobal.ExchangeRankTerms
public import ThreeGlobal.ExchangeTrial
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Fin

/-!
# Symbolic derivatives and matrix operations for the profile test

All variables are free parameters. Arithmetic takes place on expressions,
so that a polynomial identity can be checked by sparse integer arithmetic.
-/

@[expose] public section
namespace ThreePlane.Compute.Jacobian

open MvPolynomial

abbrev Expr (T : Type) := Term T Empty

variable {T E : Type} [CommRing E] (x : T → E) (y : Empty → E)

def literal (a : Expr T) (n : ℤ) : Bool :=
  match a with
  | .lit m => m == n
  | _ => false

private theorem eval_literal {a : Expr T} {n : ℤ} (h : literal a n = true) :
    a.eval x y = n := by
  cases a <;> simp [literal] at h
  subst_vars
  rfl

/-- Omit literal zeros in sums. -/
def plus (a b : Expr T) : Expr T :=
  if literal a 0 then b else if literal b 0 then a else a + b

/-- Omit products vanishing by support or by differentiation. -/
def times (a b : Expr T) : Expr T :=
  if literal a 0 then 0 else if literal b 0 then 0 else
  if literal a 1 then b else if literal b 1 then a else a * b

@[simp] theorem eval_plus (a b : Expr T) :
    (plus a b).eval x y = a.eval x y + b.eval x y := by
  unfold plus
  split_ifs with h h
  · simp [eval_literal x y h]
  · simp [eval_literal x y h]
  · rfl

@[simp] theorem eval_times (a b : Expr T) :
    (times a b).eval x y = a.eval x y * b.eval x y := by
  unfold times
  split_ifs with h h h h
  · simp [eval_literal x y h]
  · simp [eval_literal x y h]
  · simp [eval_literal x y h]
  · simp [eval_literal x y h]
  · rfl

/-- Formal differentiation in a parameter. -/
def diff [DecidableEq T] (j : T) : Expr T → Expr T
  | .lit _ => 0
  | .par i => if i = j then 1 else 0
  | .var i => i.elim
  | .plus a b => plus (diff j a) (diff j b)
  | .times a b => plus (times (diff j a) b) (times a (diff j b))

theorem eval_diff [DecidableEq T] (j : T) (a : Expr T) (z : Empty → MvPolynomial T E) :
    (diff j a).eval X z = pderiv j (a.eval X z) := by
  induction a with
  | lit n =>
    rw [diff, Term.eval_zero, Term.eval, ← map_intCast (C : E →+* MvPolynomial T E),
      pderiv_C]
  | par i => by_cases h : i = j <;> simp [diff, h]
  | var i => exact i.elim
  | plus a b ha hb => rw [diff, eval_plus, ha, hb, Term.eval, map_add]
  | times a b ha hb =>
    rw [diff, eval_plus, eval_times, eval_times, ha, hb, Term.eval, pderiv_mul]

variable {r s t : ℕ}

def product (A : Matrix (Fin r) (Fin s) (Expr T)) (B : Matrix (Fin s) (Fin t) (Expr T)) :
    Matrix (Fin r) (Fin t) (Expr T) :=
  Matrix.of fun i j => (List.ofFn fun k => times (A i k) (B k j)).foldr plus 0

private theorem eval_sum (l : List (Expr T)) :
    (l.foldr plus 0).eval x y = (l.map (Term.eval x y)).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

@[simp] theorem map_product (A : Matrix (Fin r) (Fin s) (Expr T))
    (B : Matrix (Fin s) (Fin t) (Expr T)) :
    (product A B).map (Term.eval x y) = A.map (Term.eval x y) * B.map (Term.eval x y) := by
  ext i j
  simp [product, eval_sum, List.map_ofFn, Fin.sum_ofFn, Matrix.mul_apply, Function.comp_def]

/-- Cofactors computed by row replacement, also valid in dimensions zero and one. -/
def adj (A : Matrix (Fin r) (Fin r) (Expr T)) :
    Matrix (Fin r) (Fin r) (Expr T) :=
  Matrix.of fun i j => Term.det (A.updateRow j (Pi.single i 1))

@[simp] theorem map_adj (A : Matrix (Fin r) (Fin r) (Expr T)) :
    (adj A).map (Term.eval x y) = (A.map (Term.eval x y)).adjugate := by
  ext i j
  rw [Matrix.map_apply, adj, Matrix.of_apply, Term.eval_det, Matrix.map_updateRow,
    Matrix.adjugate_apply]
  have e : Term.eval x y ∘ (Pi.single i 1 : Fin r → Expr T) = Pi.single i 1 := by
    funext k
    by_cases h : k = i <;> simp [h]
  rw [e]

end ThreePlane.Compute.Jacobian
