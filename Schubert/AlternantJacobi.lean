module

public import Schubert.AlternantFactors
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-!
# Jacobi–Trudi and the alternant

The matrix with entries Xᵢ raised to arbitrary column exponents factors
into signed elementary rows and a matrix of shifted complete functions.
At the descending staircase the latter factor is unit lower triangular.
No assumption on the order or distinctness of the exponents is needed.
-/

noncomputable section
namespace Schubert.Alternant
open MvPolynomial Finset

variable {k : ℕ}

/-- Signed elementary functions of all but the row variable. -/
def elementaryRows (k : ℕ) : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k) ℤ) :=
  Matrix.of fun i j => (Delete.factors (univ.erase i)).coeff (k-1-j.val)

/-- The complete-function matrix in the Jacobi–Trudi identity. -/
def completeMatrix (b : Fin k → ℕ) : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k) ℤ) :=
  Matrix.of fun i j => h k (b j) (k-1-i.val)

theorem factorization (b : Fin k → ℕ) :
    elementaryRows k * completeMatrix b = Matrix.of fun i j => (X i) ^ b j := by
  apply Matrix.ext
  intro i j
  let f := fun d => (Delete.factors (univ.erase i)).coeff d * h k (b j) d
  rw [Matrix.mul_apply,Matrix.of_apply]
  exact (Fin.sum_univ_eq_sum_range (fun l => f (k-1-l)) k).trans
    ((sum_range_reflect f k).trans (Delete.one_variable i (b j)))

theorem complete_staircase (k : ℕ) :
    (completeMatrix (weight (0 : Fin k → ℕ))).det = 1 := by
  have lower : (completeMatrix (weight (0 : Fin k → ℕ))).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hi := i.isLt
    have hj := j.isLt
    have lt : i.val < j.val := hij
    simp only [completeMatrix,Matrix.of_apply,weight,Pi.zero_apply,zero_add,h]
    exact ite_eq_right (by omega)
  rw [Matrix.det_of_isLowerTriangular _ lower]
  exact prod_eq_one fun i _ => by
    have := i.isLt
    simp [completeMatrix,weight,h]
    omega

theorem elementary_det (k : ℕ) : (elementaryRows k).det = delta k := by
  have he := congrArg Matrix.det (factorization (weight (0 : Fin k → ℕ)))
  rw [Matrix.det_mul,complete_staircase,mul_one] at he
  exact he

theorem jacobiTrudi (b : Fin k → ℕ) :
    delta k * (Matrix.of fun i j : Fin k => h k (b j) (k-1-i.val)).det = alt b := by
  rw [← elementary_det,← Matrix.det_mul]
  exact congrArg Matrix.det (factorization b)

end Schubert.Alternant
