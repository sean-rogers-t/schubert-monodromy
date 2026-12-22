module

public import Schubert.StaircaseRows
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

@[expose] public section

/-! # Alternants and the rectangle coefficient -/

noncomputable section
namespace Schubert.Alternant
open MvPolynomial Finset

variable {k m s : ℕ}

/-- Convert ordinary exponent tuples to polynomial monomial indices. -/
def exp (x : Fin k → ℕ) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm x

@[simp] theorem exp_apply (x : Fin k → ℕ) (i : Fin k) : exp x i = x i := rfl

def weight (x : Fin k → ℕ) (i : Fin k) : ℕ := x i + (k-1-i.val)

/-- Alternating determinant with exponents in the given column order. -/
def alt (b : Fin k → ℕ) : MvPolynomial (Fin k) ℤ :=
  Matrix.det (Matrix.of fun i j => (X i) ^ b j)

/-- The sign convention uses descending powers along the columns. -/
def delta (k : ℕ) := alt (weight (0 : Fin k → ℕ))

/-- Vandermonde coefficient functional for the k by m rectangle. -/
def integral (m : ℕ) (p : MvPolynomial (Fin k) ℤ) : ℤ :=
  (delta k * p).coeff (exp (weight (fun _ : Fin k => m)))

end Schubert.Alternant
