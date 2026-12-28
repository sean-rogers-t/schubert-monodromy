module

public import ThreeGlobal.ExchangeFormula
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Compute one-variable degrees and evaluate at integer grid points,
leaving every other variable symbolic. The bounds do not assume that
specialization preserves the leading coefficients. -/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open Polynomial
variable {T σ E : Type} [DecidableEq σ] [Field E]

def put {A : Type} (i : σ) (z : A) (y : σ → A) (j : σ) : A :=
  if j = i then z else y j

def bound (i : σ) : Term T σ → ℕ
  | .lit _ | .par _ => 0
  | .var j => if j = i then 1 else 0
  | .plus p q => max (bound i p) (bound i q)
  | .times p q => bound i p + bound i q

def atNat (i : σ) (r : ℕ) : Term T σ → Term T σ
  | .lit t => .lit t
  | .par t => .par t
  | .var j => if j = i then .lit r else .var j
  | .plus p q => atNat i r p + atNat i r q
  | .times p q => atNat i r p * atNat i r q

def power (p : Term T σ) : ℕ → Term T σ
  | 0 => 1
  | n+1 => power p n * p

variable (i : σ) (x : T → E) (y : σ → E)

omit [DecidableEq σ] in
theorem eval_power (p : Term T σ) (n : ℕ) :
    Term.eval x y (power p n) = (Term.eval x y p)^n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,Term.eval_mul,ih,pow_succ]

theorem eval_atNat (r : ℕ) (p : Term T σ) :
    Term.eval x y (atNat i r p) = Term.eval x (put i (r : E) y) p := by
  induction p with
  | var j =>
    by_cases h : j = i <;> simp [atNat,Term.eval,put,h]
  | _ => simp [atNat,Term.eval, *]

noncomputable def view (p : Term T σ) : E[X] :=
  Term.eval (C ∘ x) (put i X (C ∘ y)) p

theorem eval_view (z : E) (p : Term T σ) :
    (view i x y p).eval z = Term.eval x (put i z y) p := by
  unfold view
  induction p with
  | lit n => rw [Term.eval,Term.eval,eval_intCast]
  | var j => by_cases h : j = i <;> simp [Term.eval,put,h]
  | _ => simp [Term.eval, *]

theorem deg_view (p : Term T σ) : (view i x y p).natDegree ≤ bound i p := by
  unfold view
  induction p with
  | lit n => simp [Term.eval,bound]
  | par t => simp [Term.eval,bound]
  | var j => by_cases h : j = i <;> simp [Term.eval,put,h,bound]
  | plus p q u v =>
    rw [Term.eval,bound]
    exact (natDegree_add_le _ _).trans (max_le_max u v)
  | times p q u v =>
    rw [Term.eval,bound]
    exact natDegree_mul_le.trans (Nat.add_le_add u v)

end ThreePlane.Compute.Eliminate
