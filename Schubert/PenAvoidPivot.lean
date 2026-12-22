module

public import Schubert.GenericInput

@[expose] public section

/-! # A principal chart for the map from raw frames to input planes

Given full frames at one field point, choose one maximal minor of each.
After inverting their product the universal columns span actual points
of the Grassmannians, compatible with every field specialization.
-/

noncomputable section
namespace Schubert.PenAvoid
open MvPolynomial FrameMap FrameInputs Global Intrinsic Reindex Descent
open GrassIncidence GrassGraph

universe u
variable {k K R A α β ι : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing R] [CommRing A] [Fintype α] [Fintype β] {d : ι → ℕ}

omit [Fintype α] [Fintype β] in
theorem pivot_det_map (ρ : R →+* A) (F : Target R α β d) (i : ι)
    (u : Unit ⊕ Fin (d i) ↪ α ⊕ β) :
    ρ (pivot F i u).toMatrix'.det = (pivot (targetMap ρ F) i u).toMatrix'.det := by
  rw [ρ.map_det]
  congr 1
  ext r c
  change ρ ((pivot F i u).toMatrix' r c) = _
  rw [LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply]
  simp only [pivot,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,splitRows_proj]
  have eq : coeffsOf A (d i) (Pi.single c 1) =
      mapCoeffs ρ (coeffsOf R (d i) (Pi.single c 1)) := by
    apply Prod.ext
    · change (Pi.single c 1 : Unit ⊕ Fin (d i) → A) (.inl ()) =
        ρ ((Pi.single c 1 : Unit ⊕ Fin (d i) → R) (.inl ()))
      simp [Pi.single_apply]
    · funext j
      change (Pi.single c 1 : Unit ⊕ Fin (d i) → A) (.inr j) =
        ρ ((Pi.single c 1 : Unit ⊕ Fin (d i) → R) (.inr j))
      simp [Pi.single_apply]
  rw [eq,frameLin_mapCoeffs]
  cases u r <;> rfl

omit [Fintype α] [Fintype β] in
theorem pivot_bijective (F : Target R α β d) (i : ι)
    (u : Unit ⊕ Fin (d i) ↪ α ⊕ β) (h : IsUnit (pivot F i u).toMatrix'.det) :
    Function.Bijective ((proj (splitRows R u)).comp (frameLin F i)) := by
  have bij : Function.Bijective (pivot F i u) := by
    let M := (pivot F i u).toMatrix'
    rw [← funext (LinearMap.toMatrix'_mulVec (pivot F i u))]
    have left : Function.LeftInverse (M⁻¹).mulVec M.mulVec := fun x => by
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M h,Matrix.one_mulVec]
    have right : Function.RightInverse (M⁻¹).mulVec M.mulVec := fun x => by
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M h,Matrix.one_mulVec]
    exact ⟨left.injective,right.surjective⟩
  have eq : (pivot F i u) ∘ (coeffsOf R (d i)).symm =
      ⇑((proj (splitRows R u)).comp (frameLin F i)) := by
    funext x
    simp [pivot]
  rw [← eq]
  exact bij.comp (coeffsOf R (d i)).symm.bijective

variable [Fintype ι] {a : ι → ℕ}

/-- The universal target frame over the polynomial ring. -/
abbrev universal (k α β : Type u) [Field k] [Fintype β] {ι : Type u} (a : ι → ℕ) :
    Target (MvPolynomial (TgtIdx α β a) k) α β (fun i => Fintype.card β - a i) :=
  (tEquiv (a := a)).symm X

omit [Fintype α] [Fintype ι] in
theorem eval_universal (k : Type u) [Field k] [Algebra k K] (y : TgtIdx α β a → K) :
    targetMap (aeval y : MvPolynomial (TgtIdx α β a) k →ₐ[k] K).toRingHom (universal k α β a) =
      (tEquiv (a := a)).symm y := by
  rw [universal,Relative.target_unflatten]
  exact congrArg (tEquiv (a := a)).symm (funext fun i => aeval_X y i)

theorem localize_planes (ρ : R →+* K)
    (H : Target R α β (fun i => Fintype.card β - a i))
    (inj : ∀ i, Function.Injective (frame (targetMap ρ H) i)) :
    ∃ P : R, ρ P ≠ 0 ∧ ∃ D : Inputs (Localization.Away P) α β (Model.inputRanks α β a),
      ∀ i, (D i).toSubmodule = LinearMap.range
        (frameLin (targetMap (algebraMap R (Localization.Away P)) H) i) := by
  classical
  let Y := targetMap ρ H
  choose u hu using fun i => special_pivot Y i (inj i)
  let p : ι → R := fun i => (pivot H i (u i)).toMatrix'.det
  let P := ∏ i, p i
  have hp (i : ι) : ρ (p i) ≠ 0 := by
    change ρ (pivot H i (u i)).toMatrix'.det ≠ 0
    rw [pivot_det_map ρ H i (u i),← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit,funext (LinearMap.toMatrix'_mulVec (pivot Y i (u i)))]
    exact (hu i).comp (coeffsOf K _).injective
  have hn : ρ P ≠ 0 := by
    unfold P
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  let A := Localization.Away P
  let F := targetMap (algebraMap R A) H
  have bij (i : ι) : Function.Bijective ((proj (splitRows A (u i))).comp (frameLin F i)) := by
    refine pivot_bijective F i (u i) ?_
    unfold F
    rw [← pivot_det_map (algebraMap R A) H i (u i)]
    exact IsLocalization.Away.isUnit_of_dvd P (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
  have ex : ∃ D : Inputs A α β (Model.inputRanks α β a),
      ∀ i, (D i).toSubmodule = LinearMap.range (frameLin F i) := by
    have hr : Model.inputRanks α β a = fun i => Fintype.card ↥((Set.range (u i))ᶜ) := by
      funext i
      rw [Fintype.card_compl_set,← Fintype.card_congr (Equiv.ofInjective _ (u i).injective)]
      simp only [Model.inputRanks,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    rw [hr]
    exact ⟨fun i => point (splitRows A (u i)) (Pi.basisFun A _)
      (ofFrame _ (frameLin F i) (bij i)), fun i => point_ofFrame_toSubmodule _ _ _ _⟩
  exact ⟨P,hn,ex⟩

theorem frame_chart (hk : 0 < Fintype.card α)
    (y : TgtIdx α β a → K) (inj : ∀ i, Function.Injective (frame ((tEquiv (a := a)).symm y) i)) :
    ∃ P : MvPolynomial (TgtIdx α β a) k, aeval y P ≠ 0 ∧
      ∃ D : Inputs (Localization.Away P) α β (Model.inputRanks α β a),
        ∀ (E : Type u) [Field E] [Algebra k E] (z : TgtIdx α β a → E)
          (φ : Localization.Away P →ₐ[k] E),
          (∀ r : MvPolynomial (TgtIdx α β a) k, φ (algebraMap _ (Localization.Away P) r) = aeval z r) →
          ∃ j, mapInputs φ.toRingHom D = inputPoints ((tEquiv (a := a)).symm z) j := by
  let R := MvPolynomial (TgtIdx α β a) k
  let H := universal k α β a
  obtain ⟨P,hn,D,hD⟩ := localize_planes (a := a) (aeval y : R →ₐ[k] K).toRingHom H
    (by rw [eval_universal]; exact inj)
  let F := targetMap (algebraMap R (Localization.Away P)) H
  refine ⟨P,hn,D,?_⟩
  intro E _ _ z φ lift
  have he : targetMap φ.toRingHom F = (tEquiv (a := a)).symm z := by
    apply (tEquiv (a := a)).injective
    unfold F H
    rw [tEquiv_targetMap,tEquiv_targetMap,universal,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact funext fun i => (lift (X i)).trans (aeval_X z i)
  have j := frame_lift_injective hk φ.toRingHom D F hD
  rw [he] at j
  exact ⟨j,map_inputFrame φ.toRingHom D F hD _ j he⟩

end Schubert.PenAvoid
