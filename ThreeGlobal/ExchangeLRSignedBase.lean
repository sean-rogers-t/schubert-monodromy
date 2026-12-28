module

public import ThreeGlobal.ExchangeLRPathSizes
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Finite differences for the two-row answer
The argument is signed because a subset shift can move past the left endpoint.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed

def diff (f : ℤ → ℤ) : List ℕ → ℤ → ℤ
  | [], x => f x
  | a :: l, x => diff f l x - diff f l (x - (a : ℤ) - 1)

/-- The coefficients of the reciprocal denominator before applying the shifts.
Only lengths at least one will be used. -/
def kernel : ℕ → ℤ → ℤ
  | 0, _ => 0
  | 1, x => if x = 0 then 1 else 0
  | d+2, x => if x < 0 then 0 else ((x.toNat + d).choose d : ℤ)

def value (l : List ℕ) (x : ℤ) : ℤ :=
  diff (kernel l.length) l x

theorem diff_perm {l r : List ℕ} (p : l.Perm r) (f : ℤ → ℤ) (x : ℤ) :
    diff f l x = diff f r x := by
  induction p generalizing x with
  | nil => rfl
  | cons a _ ih => simp only [diff,ih]
  | swap a b t =>
    simp only [diff]
    rw [show x - (a : ℤ) - 1 - b - 1 = x - b - 1 - a - 1 by omega]
    omega
  | trans _ _ ih jh => exact (ih x).trans (jh x)

theorem value_perm {l r : List ℕ} (p : l.Perm r) (x : ℤ) :
    value l x = value r x := by rw [value,value,p.length_eq,diff_perm p]

end ThreePlane.Compute.LR.Signed
