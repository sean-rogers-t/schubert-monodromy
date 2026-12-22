module

public import Schubert.SliceIdeal
public import Schubert.ChartBase

@[expose] public section

/-!
# Ring points of the normalized chart equations

The target slice equations impose the identity projection on the input
frames over any algebra of the ground field. Pulling these equations back
by the polynomial frame map imposes exactly the same normalization on the
frames obtained by forgetting the marks.
-/

noncomputable section
namespace Schubert.Descent
open FrameMap GrassIncidence Jet MvPolynomial

variable {K R α β ι : Type*} [Field K] [CommRing R] [Algebra K R]

private theorem eval_constraints_X {τ : Type*} [Fintype τ] [DecidableEq τ]
    (L : (τ → K) →ₗ[K] (τ → K)) (M : (τ → R) →ₗ[R] (τ → R))
    (h : ∀ b : τ → K, M (fun i ↦ algebraMap K R (b i)) = fun i ↦ algebraMap K R (L b i))
    (x : τ → R) (y : τ → K) (i : τ) :
    aeval x (constraints L X y i) = M (x - fun j ↦ algebraMap K R (y j)) i := by
  have coeff (j : τ) : algebraMap K R (L (Pi.single j 1) i) = M (Pi.single j 1) i := by
    have single : (fun r ↦ algebraMap K R ((Pi.single j 1 : τ → K) r)) = Pi.single j 1 := by
      funext r
      simp [Pi.single_apply]
    exact (congrFun (h (Pi.single j 1)) i).symm.trans (congrArg (fun v ↦ M v i) single)
  rw [← LinearMap.toMatrix'_mulVec M]
  simp only [constraints, map_sum, map_mul, map_sub, aeval_C, aeval_X, coeff,
    Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply, Pi.sub_apply]

variable [Fintype α] [Fintype β] {a : ι → ℕ}

/-- The polynomial frame map specializes to the actual forgetful map. -/
theorem eval_polynomials_ring (K : Type*) [Field K] [Algebra K R] (w : SFrame R α β a) :
    (fun j ↦ aeval (sEquiv (a := a) w) (polynomials K α β a j)) =
      tEquiv (a := a) (forget w) := by
  let A : Src K α β a →ₐ[K] R := aeval (sEquiv (a := a) w)
  have h := map_polynomial (a := a) A.toRingHom X
  have vars : (fun i ↦ A.toRingHom (X i)) = sEquiv (a := a) w := funext fun _ ↦ aeval_X _ _
  rw [vars, LinearEquiv.symm_apply_apply] at h
  exact h

theorem eval_pullback_ring (w : SFrame R α β a) (b : Tgt K α β a) :
    aeval (sEquiv (a := a) w) (aeval (polynomials K α β a) b) =
      aeval (tEquiv (a := a) (forget w)) b := by
  rw [comp_aeval_apply, eval_polynomials_ring]

variable [Fintype ι] [DecidableEq (TgtIdx α β a)] {γ : ι → Type*}
  (s : Splittings K α β (fun i ↦ Fintype.card β - a i) γ)
  (s' : Splittings R α β (fun i ↦ Fintype.card β - a i) γ)
  (h : Compatible s s') (z : SFrame K α β a) (norm : Normalized s (forget z))

include h norm

/-- Vanishing of the target slice ideal is exactly normalization of the input frames. -/
theorem targetI_iff (Y : Target R α β (fun i ↦ Fintype.card β - a i)) :
    targetI s z ≤ RingHom.ker (aeval (tEquiv (a := a) Y) : Tgt K α β a →ₐ[K] R).toRingHom ↔
      Normalized s' Y := by
  rw [← P_zero_iff (a := a) s' _ Y (normalized_map s s' h _ norm),
    tEquiv_targetMap, targetI, Ideal.span_le, Set.range_subset_iff, funext_iff]
  apply forall_congr'
  intro i
  change aeval (tEquiv (a := a) Y)
    (constraints (P (a := a) s (forget z)) X (values z) i) = 0 ↔ _
  rw [eval_constraints_X _ _ (P_compatible (a := a) s s' h (forget z))]
  rfl

/-- The source slice is the preimage of the normalized target on ring points. -/
theorem sourceI_iff (w : SFrame R α β a) :
    sourceI s z ≤ RingHom.ker (aeval (sEquiv (a := a) w) : Src K α β a →ₐ[K] R).toRingHom ↔
      Normalized s' (forget w) := by
  rw [← slice_pull, Ideal.map_le_iff_le_comap, ← targetI_iff s s' h z norm]
  suffices Ideal.comap (aeval (polynomials K α β a) : Tgt K α β a →ₐ[K] Src K α β a)
      (RingHom.ker (aeval (sEquiv (a := a) w) : Src K α β a →ₐ[K] R).toRingHom) =
      RingHom.ker (aeval (tEquiv (a := a) (forget w)) : Tgt K α β a →ₐ[K] R).toRingHom by
    rw [this]
  apply Ideal.ext
  intro b
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
  exact (congrArg (fun x ↦ x = 0) (eval_pullback_ring w b)).to_iff

end Schubert.Descent
