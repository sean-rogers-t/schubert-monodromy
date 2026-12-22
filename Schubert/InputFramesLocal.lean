module

public import Schubert.InputFrames

@[expose] public section

/-! # Lifting unnormalized frames over a based local algebra -/

noncomputable section
namespace Schubert.Reindex
open Module FrameMap FrameInputs Global Intrinsic Descent GrassIncidence GrassGraph

variable {K R E α β ι : Type*} [Field K] [CommRing R] [Algebra K R] [Field E]
  [Fintype α] [Fintype β] {d : ι → ℕ} {a : ι → ℕ}

theorem invertible_coefficients (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    {n : ℕ} (f : (R × (Fin n → R)) →ₗ[R] (R × (Fin n → R)))
    (red : ∀ c, mapCoeffs ρ.toRingHom (f c) = mapCoeffs ρ.toRingHom c) :
    Function.Bijective f := by
  let b := coeffBasis R n
  have comm (x : R × (Fin n → R)) (j : Unit ⊕ Fin n) :
      ρ (b.repr x j) = (coeffBasis K n).repr (mapCoeffs ρ.toRingHom x) j := by
    simp only [b, coeffBasis, Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr]
    cases j <;> rfl
  have mat : ρ.mapMatrix (LinearMap.toMatrix b b f) = 1 := by
    ext j i
    change ρ (LinearMap.toMatrix b b f j i) = (1 : Matrix _ _ K) j i
    rw [LinearMap.toMatrix_apply, comm, red, ← comm, Basis.repr_self_apply,
      Matrix.one_apply, apply_ite ρ, map_one, map_zero]
    simp only [show i = j ↔ j = i from eq_comm]
  have unit : IsUnit (LinearMap.toMatrix b b f).det := by
    apply hρ
    rw [ρ.map_det, mat, Matrix.det_one]
    exact one_ne_zero
  exact (LinearEquiv.ofIsUnitDet unit).bijective

/-- Arbitrary perturbations retain the pivot chart of a centered frame.
There is no normalization hypothesis on the perturbed entries. -/
theorem frame_lift_pivot (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (y : Target K α β d) (inj : ∀ i, Function.Injective (frame y i))
    (F : Target R α β d) (red : targetMap ρ.toRingHom F = y) (i : ι) :
    Function.Bijective ((proj (extendSplittings R (centered y inj) i)).comp (frameLin F i)) := by
  apply invertible_coefficients ρ hρ
  intro c
  rw [LinearMap.comp_apply, ← reduce_proj ρ, ← frameLin_mapCoeffs, red]
  exact LinearMap.congr_fun (centered_normal y inj i) _

/-- Take the image subspaces of any local deformations of independent
columns. The quotient ranks do not change. -/
theorem frame_lift (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (y : Target K α β (fun i => Fintype.card β - a i))
    (inj : ∀ i, Function.Injective (frame y i))
    (F : Target R α β (fun i => Fintype.card β - a i)) (red : targetMap ρ.toRingHom F = y) :
    ∃ D : Inputs R α β (Model.inputRanks α β a),
      ∀ i, (D i).toSubmodule = LinearMap.range (frameLin F i) := by
  let d := fun i => Fintype.card β - a i
  let e := extendSplittings R (centered y inj)
  have hp := frame_lift_pivot ρ hρ y inj F red
  have hr : Model.inputRanks α β a = fun i => Fintype.card (Co K α β d i) := by
    funext i
    simp only [Co,Fintype.card_fin,finrank_prod,finrank_self,finrank_pi,Model.inputRanks,d]
  rw [hr]
  exact ⟨fun i => point (e i) (Pi.basisFun R _) (ofFrame (e i) (frameLin F i) (hp i)),
    fun i => point_ofFrame_toSubmodule _ _ _ _⟩

/-- Taking ranges of the frames commutes with arbitrary ring change. -/
theorem frame_lift_range {S : Type*} [CommRing S] (j : R →+* S)
    (D : Inputs R α β (Model.inputRanks α β a))
    (F : Target R α β (fun i => Fintype.card β - a i))
    (span : ∀ i, (D i).toSubmodule = LinearMap.range (frameLin F i)) (i : ι) :
    (mapInputs j D i).toSubmodule = LinearMap.range (frameLin (targetMap j F) i) := by
  have h := mapPlane_extends j (D i)
  rw [span i] at h
  exact Eq.trans (Eq.symm h) (extends_frameLin j F i)

/-- In every field fiber the same columns remain independent. -/
theorem frame_lift_injective (hk : 0 < Fintype.card α) (j : R →+* E)
    (D : Inputs R α β (Model.inputRanks α β a))
    (F : Target R α β (fun i => Fintype.card β - a i))
    (span : ∀ i, (D i).toSubmodule = LinearMap.range (frameLin F i)) (i : ι) :
    Function.Injective (frame (targetMap j F) i) := by
  let L := frameLin (targetMap j F) i
  have h : finrank E (mapInputs j D i).toSubmodule + (Fintype.card α +
      Fintype.card β - (1 + (Fintype.card β - a i))) =
      finrank E ((α → E) × (β → E)) := GrassField.dimension (mapInputs j D i)
  rw [frame_lift_range j D F span i,finrank_prod,finrank_pi,finrank_pi] at h
  have r := L.finrank_range_add_finrank_ker
  rw [finrank_prod,finrank_self,finrank_pi,Fintype.card_fin] at r
  change Function.Injective L
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  change finrank E L.range + _ = _ at h
  omega

theorem map_inputFrame (j : R →+* E)
    (D : Inputs R α β (Model.inputRanks α β a))
    (F : Target R α β (fun i => Fintype.card β - a i))
    (span : ∀ i, (D i).toSubmodule = LinearMap.range (frameLin F i))
    (y : Target E α β (fun i => Fintype.card β - a i))
    (inj : ∀ i, Function.Injective (frame y i)) (eq : targetMap j F = y) :
    mapInputs j D = inputPoints y inj := by
  funext i
  apply Grassmannian.ext
  rw [frame_lift_range j D F span i,eq]
  rfl

end Schubert.Reindex
