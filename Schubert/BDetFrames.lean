module

public import Schubert.BDetRows

@[expose] public section

/-! # Change of frames and mark scales

We compare the two augmented maps by a commutative square. The determinant
of the domain change includes precomposition and postcomposition on the
space of graph velocities. The last target coordinate has weight two.
-/

noncomputable section
namespace Schubert.BDet
open Module

variable {E F V ι : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V]

theorem det_square (A B : E →ₗ[ℂ] F) (e : F ≃ₗ[ℂ] E)
    (a : E →ₗ[ℂ] E) (b : F →ₗ[ℂ] F) (h : ∀ x, B (a x) = b (A x)) :
    LinearMap.det (e.toLinearMap.comp B) * LinearMap.det a =
      LinearMap.det (e.toLinearMap.comp A) * LinearMap.det b := by
  have eq : (e.toLinearMap.comp B).comp a =
      (e.toLinearMap.comp (b.comp e.symm.toLinearMap)).comp (e.toLinearMap.comp A) := by
    apply LinearMap.ext
    intro x
    change e (B (a x)) = e (b (e.symm (e (A x))))
    rw [h, LinearEquiv.symm_apply_apply]
  rw [← LinearMap.det_comp, eq, LinearMap.det_comp, LinearMap.det_conj, mul_comm]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- Precomposition acts by the transpose on each target row. -/
theorem det_pre (S : E →ₗ[ℂ] E) (F : Type) [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] :
    LinearMap.det (LinearMap.lcomp ℂ F S) = LinearMap.det S ^ finrank ℂ F := by
  let b := finBasis ℂ F
  let e : (E →ₗ[ℂ] F) ≃ₗ[ℂ] (Fin (finrank ℂ F) → E →ₗ[ℂ] ℂ) :=
    ((LinearEquiv.refl ℂ E).arrowCongr b.equivFun).trans (LinearEquiv.linearMapPi ℂ).symm
  let g := fun _ : Fin (finrank ℂ F) => S.dualMap
  rw [det_intertwine _ (LinearMap.piMap g) e (fun _ => rfl)]
  simp only [LinearMap.piMap, LinearMap.det_pi, g, LinearMap.det_dualMap,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Postcomposition acts on each domain column. -/
theorem det_post (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (L : F →ₗ[ℂ] F) :
    LinearMap.det (LinearMap.compRight (M := E) ℂ L) = LinearMap.det L ^ finrank ℂ E := by
  let b := finBasis ℂ E
  let e : (E →ₗ[ℂ] F) ≃ₗ[ℂ] (Fin (finrank ℂ E) → F) := (b.constr ℂ).symm
  let g := fun _ : Fin (finrank ℂ E) => L
  rw [det_intertwine _ (LinearMap.piMap g) e (fun _ => rfl)]
  simp only [LinearMap.piMap, LinearMap.det_pi, g, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

variable (W : ι → Submodule ℂ V) (i : ι)

private def sourceChange (S : E ≃ₗ[ℂ] E) (L : F ≃ₗ[ℂ] F) (r : ι → ℂ) :
    D E F W →ₗ[ℂ] D E F W :=
  ((LinearMap.lcomp ℂ F S.toLinearMap).comp (LinearMap.compRight ℂ L.toLinearMap)).prodMap
    (diag W fun j => r j • LinearMap.id)

private def targetChange (L : F ≃ₗ[ℂ] F) (r : ι → ℂ) :
    R ι F →ₗ[ℂ] R ι F :=
  (LinearMap.piMap (fun j => r j • L.toLinearMap)).prodMap
    ((LinearMap.piMap (fun j => r j • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))).prodMap
      (r i ^ 2 • LinearMap.id))

variable [FiniteDimensional ℂ V] [Fintype ι]

private theorem det_sourceChange (S : E ≃ₗ[ℂ] E) (L : F ≃ₗ[ℂ] F) (r : ι → ℂ) :
    LinearMap.det (sourceChange W S L r) =
      LinearMap.det S.toLinearMap ^ finrank ℂ F * LinearMap.det L.toLinearMap ^ finrank ℂ E *
        ∏ j, r j ^ finrank ℂ (W j) := by
  rw [sourceChange, LinearMap.det_prodMap, LinearMap.det_comp, det_pre, det_post, det_diag]
  simp only [LinearMap.det_smul, LinearMap.det_id, mul_one]

private theorem det_targetChange (L : F ≃ₗ[ℂ] F) (r : ι → ℂ) :
    LinearMap.det (targetChange i L r) =
      LinearMap.det L.toLinearMap ^ Fintype.card ι * (∏ j, r j ^ (finrank ℂ F + 1)) * r i ^ 2 := by
  simp only [targetChange, LinearMap.det_prodMap, LinearMap.piMap, LinearMap.det_pi,
    LinearMap.det_smul, LinearMap.det_id, finrank_self, pow_zero, one_mul, mul_one,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, pow_succ]
  ac_rfl

variable (v : ι → E) (m : ∀ j, W j) (Q : V →ₗ[ℂ] F)
    (l : ∀ j, W j →ₗ[ℂ] ℂ) (ψ : W i →ₗ[ℂ] W i →ₗ[ℂ] ℂ) (e : R ι F ≃ₗ[ℂ] D E F W)

/-- Cleared transformation law. It remains valid at zero scales and
requires no transversality or invertibility of the augmented map. -/
theorem change_frames (S : E ≃ₗ[ℂ] E) (L : F ≃ₗ[ℂ] F) (r : ι → ℂ) :
    det W i (fun j => r j • S.symm (v j)) (fun j => r j • m j)
      (L.toLinearMap.comp Q) l ψ e *
      (LinearMap.det S.toLinearMap ^ finrank ℂ F * LinearMap.det L.toLinearMap ^ finrank ℂ E *
        ∏ j, r j ^ finrank ℂ (W j)) =
    det W i v m Q l ψ e *
      (LinearMap.det L.toLinearMap ^ Fintype.card ι * (∏ j, r j ^ (finrank ℂ F + 1)) *
        r i ^ 2) := by
  rw [← det_sourceChange W S L r, ← det_targetChange i L r]
  apply det_square
  intro x
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) ?_)
  · change L (x.1 (S (r j • S.symm (v j)))) - L (Q ↑(r j • x.2 j)) =
      r j • L (x.1 (v j) - Q (x.2 j))
    rw [Submodule.coe_smul_of_tower, map_smul, LinearEquiv.apply_symm_apply, map_sub,
      map_smul, map_smul, map_smul, map_smul, smul_sub]
  · exact map_smul (l j) (r j) (x.2 j)
  · change ψ (r i • m i) (r i • x.2 i) = (r i ^ 2) • ψ (m i) (x.2 i)
    rw [map_smul ψ, LinearMap.smul_apply, map_smul, smul_smul, pow_two]

end Schubert.BDet
