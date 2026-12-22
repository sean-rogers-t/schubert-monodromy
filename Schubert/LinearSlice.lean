module

public import Schubert.FieldVelocity
public import Schubert.SecondJet

@[expose] public section

/-!
# Restriction to a linear slice of the target

The equations are the coordinates of `P (F - y)`. Surjectivity onto
the image of `P` lets us cancel the second derivatives of these equations
by a single acceleration of the source. The first and second derivative
tests then apply in the local ring of the slice.
-/

noncomputable section
namespace Schubert.Jet
open MvPolynomial

variable {K σ τ : Type*} [Field K]

/-- The target velocity along the source direction `u` at `x`. -/
def vector (x u : σ → K) (F : τ → MvPolynomial σ K) : τ → K :=
  fun i => evalK x (diff u (F i))

variable [Fintype τ] [DecidableEq τ]

/-- The equations of the inverse image of the affine subspace `y + ker P`. -/
def constraints (P : (τ → K) →ₗ[K] (τ → K)) (F : τ → MvPolynomial σ K)
    (y : τ → K) (i : τ) : MvPolynomial σ K :=
  ∑ j, C (P (Pi.single j 1) i) * (F j - C (y j))

variable (x : σ → K) (P : (τ → K) →ₗ[K] (τ → K))
  (F : τ → MvPolynomial σ K) (y : τ → K)

private theorem linear_sum (b : τ → K) (i : τ) :
    ∑ j, P (Pi.single j 1) i * b j = P b i := by
  have expand : ∑ j, b j • (Pi.single j 1 : τ → K) = b := by
    funext r
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = P (∑ j, b j • (Pi.single j 1 : τ → K)) i := by
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    _ = _ := by rw [expand]

theorem eval_constraints (i : τ) :
    evalK x (constraints P F y i) = P ((fun j => evalK x (F j)) - y) i := by
  rw [← linear_sum]
  simp only [evalK, constraints, map_sum, map_mul, map_sub, aeval_C,
    Algebra.algebraMap_self_apply, Pi.sub_apply]

theorem eval_constraints_of_base (base : ∀ i, evalK x (F i) = y i) (i : τ) :
    evalK x (constraints P F y i) = 0 := by
  rw [eval_constraints, funext base, sub_self, map_zero, Pi.zero_apply]

theorem diff_constraints_poly (v : σ → K) (i : τ) :
    diff v (constraints P F y i) = constraints P (fun j => diff v (F j)) 0 i := by
  simp only [constraints, map_sum, Derivation.leibniz, derivation_C, smul_eq_mul,
    map_sub, Pi.zero_apply, map_zero, sub_zero, mul_zero, add_zero]

theorem diff_constraints (v : σ → K) (i : τ) :
    evalK x (diff v (constraints P F y i)) = P (vector x v F) i := by
  rw [diff_constraints_poly, eval_constraints, sub_zero]
  rfl

/-- A simple parameter on a tangent line remains simple on the slice.
Its square times a local unit has order exactly two in that parameter. -/
theorem slice_order [CharZero K] (base : ∀ i, evalK x (F i) = y i)
    (onto : ∀ b : τ → K, ∃ w : σ → K, P (vector x w F) = P b)
    (f u : MvPolynomial σ K) (hf : evalK x f = 0) (hu : evalK x u ≠ 0)
    (v : σ → K) (tangent : P (vector x v F) = 0) (df : evalK x (diff v f) ≠ 0) :
    (∀ s, evalK x s ≠ 0 → s * f ∉ Ideal.span (Set.range (constraints P F y)) ⊔
      (RingHom.ker (evalK x).toRingHom) ^ 2) ∧
    (∀ s t, evalK x s ≠ 0 →
      s * (f ^ 2 * u) - f ^ 3 * t ∉ Ideal.span (Set.range (constraints P F y))) := by
  have hg := eval_constraints_of_base x P F y base
  have hd (i : τ) : evalK x (diff v (constraints P F y i)) = 0 := by
    rw [diff_constraints, tangent, Pi.zero_apply]
  obtain ⟨w, hw⟩ := onto (-(vector x v (fun j => diff v (F j))))
  have accel (i : τ) :
      evalK x (diff v (diff v (constraints P F y i)) + diff w (constraints P F y i)) = 0 := by
    rw [map_add, diff_constraints_poly P F y v, diff_constraints, diff_constraints,
      hw, map_neg, Pi.neg_apply, add_neg_cancel]
  exact ⟨first _ _ _ _ hg hd hf df, not_cube _ _ _ _ _ _ hg hd accel hf df hu⟩

/-- On the slice the square survives modulo the cube of the full point ideal,
even after multiplying by any denominator nonzero at the base point. -/
theorem slice_cube [CharZero K] (base : ∀ i, evalK x (F i) = y i)
    (onto : ∀ b : τ → K, ∃ w : σ → K, P (vector x w F) = P b)
    (f u : MvPolynomial σ K) (hf : evalK x f = 0) (hu : evalK x u ≠ 0)
    (v : σ → K) (tangent : P (vector x v F) = 0) (df : evalK x (diff v f) ≠ 0) :
    ∀ r, evalK x r ≠ 0 → r * (f ^ 2 * u) ∉ Ideal.span (Set.range (constraints P F y)) ⊔
      (RingHom.ker (evalK x).toRingHom) ^ 3 := by
  have hg := eval_constraints_of_base x P F y base
  have hd (i : τ) : evalK x (diff v (constraints P F y i)) = 0 := by
    rw [diff_constraints, tangent, Pi.zero_apply]
  obtain ⟨w, hw⟩ := onto (-(vector x v (fun j => diff v (F j))))
  have accel (i : τ) :
      evalK x (diff v (diff v (constraints P F y i)) + diff w (constraints P F y i)) = 0 := by
    rw [map_add, diff_constraints_poly P F y v, diff_constraints, diff_constraints,
      hw, map_neg, Pi.neg_apply, add_neg_cancel]
  exact not_mem_cube _ _ _ _ _ _ hg hd accel hf df hu

end Schubert.Jet
