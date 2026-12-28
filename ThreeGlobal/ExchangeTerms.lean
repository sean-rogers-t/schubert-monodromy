module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Int.Cast.Basic

/-! The language of the equations. Parameters and unknowns use different index types. -/

@[expose] public section
namespace ThreePlane.Compute

inductive Term (T σ : Type) where
  | lit (n : ℤ)
  | par (t : T)
  | var (i : σ)
  | plus (a b : Term T σ)
  | times (a b : Term T σ)

namespace Term
variable {T σ E : Type} [CommRing E]
instance : Zero (Term T σ) := ⟨.lit 0⟩
instance : One (Term T σ) := ⟨.lit 1⟩
instance : Add (Term T σ) := ⟨.plus⟩
instance : Mul (Term T σ) := ⟨.times⟩
instance : Neg (Term T σ) := ⟨fun a => .times (.lit (-1)) a⟩
instance : Sub (Term T σ) := ⟨fun a b => a + -b⟩

def eval (x : T → E) (y : σ → E) : Term T σ → E
  | .lit n => n
  | .par t => x t
  | .var i => y i
  | .plus a b => eval x y a + eval x y b
  | .times a b => eval x y a * eval x y b

variable (x : T → E) (y : σ → E)

@[simp] theorem eval_var (i : σ) : eval x y (.var i) = y i := rfl
@[simp] theorem eval_par (t : T) : eval x y (.par t) = x t := rfl
@[simp] theorem eval_zero : eval x y 0 = 0 := Int.cast_zero
@[simp] theorem eval_one : eval x y 1 = 1 := Int.cast_one
@[simp] theorem eval_add (a b : Term T σ) :
    eval x y (a + b) = eval x y a + eval x y b := rfl
@[simp] theorem eval_mul (a b : Term T σ) :
    eval x y (a * b) = eval x y a * eval x y b := rfl
@[simp] theorem eval_neg (a : Term T σ) :
    eval x y (-a) = -eval x y a := by
  change ((-1 : ℤ) : E) * eval x y a = _
  simp
@[simp] theorem eval_sub (a b : Term T σ) :
    eval x y (a - b) = eval x y a - eval x y b := by
  change eval x y (a + -b) = _
  rw [eval_add, eval_neg, sub_eq_add_neg]

end Term

def Sat {T σ E : Type} [CommRing E] (x : T → E) (p : List (Term T σ)) : Prop :=
  ∃ y : σ → E, ∀ f ∈ p, Term.eval x y f = 0

end ThreePlane.Compute
