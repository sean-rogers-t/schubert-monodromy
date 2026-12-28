module

public import ThreeGlobal.ExchangeTerms
public import Mathlib.Logic.Encodable.Pi

/-! Finite Boolean combinations of polynomial equations and inequations. -/
@[expose] public section
namespace ThreePlane.Compute

inductive QF (T σ : Type) where
  | truth
  | falsity
  | eq0 (a : Term T σ)
  | ne0 (a : Term T σ)
  | and (p q : QF T σ)
  | or (p q : QF T σ)

namespace QF
variable {T σ α E : Type} [CommRing E]

@[simp] def Holds (x : T → E) (y : σ → E) : QF T σ → Prop
  | .truth => True
  | .falsity => False
  | .eq0 a => Term.eval x y a = 0
  | .ne0 a => Term.eval x y a ≠ 0
  | .and p q => Holds x y p ∧ Holds x y q
  | .or p q => Holds x y p ∨ Holds x y q

def all (l : List α) (f : α → QF T σ) := l.foldr (fun i q => (f i).and q) truth
def any (l : List α) (f : α → QF T σ) := l.foldr (fun i q => (f i).or q) falsity

variable (x : T → E) (y : σ → E) (l : List α) (f : α → QF T σ)

@[simp] theorem holds_all : Holds x y (all l f) ↔ ∀ i ∈ l, Holds x y (f i) := by
  induction l with
  | nil => simp [all]
  | cons i t ih => change Holds x y (.and (f i) (all t f)) ↔ _; simp [ih]

@[simp] theorem holds_any : Holds x y (any l f) ↔ ∃ i ∈ l, Holds x y (f i) := by
  induction l with
  | nil => simp [any]
  | cons i t ih => change Holds x y (.or (f i) (any t f)) ↔ _; simp [ih]

end QF
end ThreePlane.Compute
