module

public import Schubert.BDetBasic

@[expose] public section

/-! # Changing the normalizing forms in the augmented determinant

Each input has its own dimension. We first compute the determinant of
a family of endomorphisms on a dependent product, then apply the
rank-one determinant identity in each input.
-/

noncomputable section
namespace Schubert.BDet
open Module

variable {E F V ι : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V]

theorem det_intertwine (a : E →ₗ[ℂ] E) (b : F →ₗ[ℂ] F) (e : E ≃ₗ[ℂ] F)
    (h : ∀ x, e (a x) = b (e x)) :
    LinearMap.det a = LinearMap.det b := by
  have eq : e.toLinearMap.comp (a.comp e.symm.toLinearMap) = b := by
    apply LinearMap.ext
    intro y
    exact (h (e.symm y)).trans (congrArg b (e.apply_symm_apply y))
  rw [← eq, LinearMap.det_conj]

def diag (W : ι → Submodule ℂ V) (f : ∀ j, W j →ₗ[ℂ] W j) :
    (∀ j, W j) →ₗ[ℂ] (∀ j, W j) :=
  LinearMap.pi fun j => (f j).comp (LinearMap.proj j)

theorem diag_apply (W : ι → Submodule ℂ V) (f : ∀ j, W j →ₗ[ℂ] W j)
    (x : ∀ j, W j) (j : ι) : diag W f x j = f j (x j) := rfl

variable [FiniteDimensional ℂ V] [Fintype ι]

theorem det_diag (W : ι → Submodule ℂ V) (f : ∀ j, W j →ₗ[ℂ] W j) :
    LinearMap.det (diag W f) = ∏ j, LinearMap.det (f j) := by
  classical
  revert W
  refine Fintype.induction_empty_option (P := fun t => ∀ (W : t → Submodule ℂ V)
    (f : ∀ j, W j →ₗ[ℂ] W j), LinearMap.det (diag W f) = ∏ j, LinearMap.det (f j)) ?_ ?_ ?_ ι
  · intro α β _ e ih W f
    let := Fintype.ofEquiv β e.symm
    let e' := (LinearEquiv.piCongrLeft ℂ (fun j => ↥(W j)) e).symm
    rw [det_intertwine _ (diag (W ∘ e) (fun j => f (e j))) e' (fun _ => rfl), ih]
    exact Equiv.prod_comp e (fun j => LinearMap.det (f j))
  · intro W f
    rw [LinearMap.det_eq_one_of_subsingleton, Fintype.prod_empty]
  · intro α _ ih W f
    let e := LinearEquiv.piOptionEquivProd ℂ (M := fun j => ↥(W j))
    let g := diag (W ∘ some) (fun j => f (some j))
    rw [det_intertwine _ ((f none).prodMap g) e (fun _ => rfl),
      LinearMap.det_prodMap, Fintype.prod_option]
    exact congrArg (LinearMap.det (f none) * ·) (ih _ _)

private def adjust (m : E) (l l' : E →ₗ[ℂ] ℂ) : E →ₗ[ℂ] E :=
  LinearMap.id + ((l' m)⁻¹ • (l - l')).smulRight m

private theorem adjust_apply (m : E) (l l' : E →ₗ[ℂ] ℂ) (x : E) :
    adjust m l l' x = x + ((l' m)⁻¹ * (l x - l' x)) • m := rfl

private theorem adjust_form (m : E) (l l' : E →ₗ[ℂ] ℂ) (h : l' m ≠ 0) (x : E) :
    l' (adjust m l l' x) = l x := by
  rw [adjust_apply, map_add, map_smul, smul_eq_mul, mul_comm _ (l' m),
    ← mul_assoc, mul_inv_cancel₀ h, one_mul, add_sub_cancel]

private theorem adjust_det [FiniteDimensional ℂ E]
    (m : E) (l l' : E →ₗ[ℂ] ℂ) (h : l' m ≠ 0) :
    LinearMap.det (adjust m l l') * l' m = l m := by
  let b := finBasis ℂ E
  have he : Global.cramerVec b LinearMap.id m = m := by
    simpa using Global.cramerVec_apply b LinearMap.id m
  rw [adjust, Global.det_add_rankOne b, he, LinearMap.det_id, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul, add_mul, one_mul, mul_comm _ (l' m),
    ← mul_assoc, mul_inv_cancel₀ h, one_mul, add_sub_cancel]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (W : ι → Submodule ℂ V) (i : ι) (v : ι → E) (m : ∀ j, W j) (Q : V →ₗ[ℂ] F)
    (l : ∀ j, W j →ₗ[ℂ] ℂ) (ψ : W i →ₗ[ℂ] W i →ₗ[ℂ] ℂ) (e : R ι F ≃ₗ[ℂ] D E F W)

/-- Changing the forms used for affine normalization. No assumption is
needed on the first set of normalizations, even if its determinant vanishes. -/
theorem change_rows (l' : ∀ j, W j →ₗ[ℂ] ℂ) (hQ : ∀ j, Q (m j) = 0)
    (hψ : ψ (m i) (m i) = 0) (hl' : ∀ j, l' j (m j) ≠ 0) :
    det W i v m Q l ψ e * (∏ j, l' j (m j)) =
      det W i v m Q l' ψ e * (∏ j, l j (m j)) := by
  let f := fun j => adjust (m j) (l j) (l' j)
  let a : D E F W →ₗ[ℂ] D E F W := LinearMap.id.prodMap (diag W f)
  have eq : T W i v m Q l ψ = (T W i v m Q l' ψ).comp a := by
    apply LinearMap.ext
    intro x
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) ?_)
    · change _ - _ = x.1 (v j) - Q ↑(adjust (m j) (l j) (l' j) (x.2 j))
      rw [adjust_apply, Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul,
        hQ, smul_zero, add_zero]
    · exact (adjust_form (m j) (l j) (l' j) (hl' j) (x.2 j)).symm
    · change ψ (m i) (x.2 i) = ψ (m i) (adjust (m i) (l i) (l' i) (x.2 i))
      rw [adjust_apply, map_add, map_smul, hψ, smul_zero, add_zero]
  have ha : LinearMap.det a * (∏ j, l' j (m j)) = ∏ j, l j (m j) := by
    rw [show a = LinearMap.id.prodMap (diag W f) from rfl, LinearMap.det_prodMap,
      LinearMap.det_id, one_mul, det_diag, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => adjust_det (m j) (l j) (l' j) (hl' j))
  rw [det, eq, ← LinearMap.comp_assoc, LinearMap.det_comp, mul_assoc, ha, det]

end Schubert.BDet
