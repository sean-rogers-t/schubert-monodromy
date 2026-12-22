module

public import Schubert.InputFramesLocal
public import Schubert.PermuteGraph

@[expose] public section

/-! # Independent frames over arbitrary local rings

For a frame specializing to independent columns in any field we find a
unit maximal minor and take the graph of the remaining coordinates. The
field need not be the residue field. In particular this works at an
arbitrary prime of a frame polynomial ring.
-/

noncomputable section
namespace Schubert.Reindex
open Module FrameMap FrameInputs Global Intrinsic Descent GrassIncidence GrassGraph

universe u
variable {K R α β ι : Type*} [Field K] [CommRing R] [Fintype α] [Fintype β] {d : ι → ℕ} {a : ι → ℕ}

def splitRows (R : Type*) [CommRing R] {α β I : Type*} (u : I ↪ α ⊕ β) :
    ((α → R) × (β → R)) ≃ₗ[R] (I → R) × (↥((Set.range u)ᶜ) → R) := by
  classical
  let e : I ⊕ ↥((Set.range u)ᶜ) ≃ α ⊕ β :=
    ((Equiv.ofInjective u u.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range u))
  exact (LinearEquiv.sumArrowLequivProdArrow α β R R).symm.trans
    ((LinearEquiv.funCongrLeft R R e).trans (LinearEquiv.sumArrowLequivProdArrow _ _ R R))

omit [Fintype α] [Fintype β] in
theorem splitRows_proj {I : Type*} (u : I ↪ α ⊕ β) (x : (α → R) × (β → R)) (i : I) :
    proj (splitRows R u) x i = coord x (u i) := rfl

def coeffsOf (R : Type*) [CommRing R] (n : ℕ) :
    (Unit ⊕ Fin n → R) ≃ₗ[R] R × (Fin n → R) :=
  (LinearEquiv.sumArrowLequivProdArrow Unit (Fin n) R R).trans
    (LinearEquiv.prodCongr (LinearEquiv.piUnique R (fun _ : Unit => R))
      (LinearEquiv.refl R _))

def pivot (F : Target R α β d) (i : ι) (u : Unit ⊕ Fin (d i) ↪ α ⊕ β) :=
  ((proj (splitRows R u)).comp (frameLin F i)).comp (coeffsOf R (d i)).toLinearMap

omit [Fintype α] [Fintype β] in
theorem pivot_map (ρ : R →+* K) (F : Target R α β d) (i : ι)
    (u : Unit ⊕ Fin (d i) ↪ α ⊕ β) :
    ρ.mapMatrix (pivot F i u).toMatrix' = (pivot (targetMap ρ F) i u).toMatrix' := by
  ext r c
  change ρ ((pivot F i u).toMatrix' r c) = _
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  simp only [pivot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, splitRows_proj]
  have eq : coeffsOf K (d i) (Pi.single c 1) =
      mapCoeffs ρ (coeffsOf R (d i) (Pi.single c 1)) := by
    apply Prod.ext
    · change (Pi.single c 1 : Unit ⊕ Fin (d i) → K) (.inl ()) = ρ ((Pi.single c 1 : Unit ⊕ Fin (d i) → R) (.inl ()))
      simp [Pi.single_apply]
    · funext j
      change (Pi.single c 1 : Unit ⊕ Fin (d i) → K) (.inr j) = ρ ((Pi.single c 1 : Unit ⊕ Fin (d i) → R) (.inr j))
      simp [Pi.single_apply]
  rw [eq,frameLin_mapCoeffs]
  cases u r <;> rfl

omit [Fintype α] [Fintype β] in
theorem lift_pivot (ρ : R →+* K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (F : Target R α β d) (i : ι) (u : Unit ⊕ Fin (d i) ↪ α ⊕ β)
    (hi : Function.Injective ((proj (splitRows K u)).comp (frameLin (targetMap ρ F) i))) :
    Function.Bijective ((proj (splitRows R u)).comp (frameLin F i)) := by
  have inj : Function.Injective (pivot (targetMap ρ F) i u) :=
    hi.comp (coeffsOf K (d i)).injective
  have unit : IsUnit (pivot F i u).toMatrix'.det := by
    apply hρ
    rw [ρ.map_det, pivot_map, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit]
    rw [funext (LinearMap.toMatrix'_mulVec (pivot (targetMap ρ F) i u))]
    exact inj
  let M := (pivot F i u).toMatrix'
  have bij : Function.Bijective (pivot F i u) := by
    rw [← funext (LinearMap.toMatrix'_mulVec (pivot F i u))]
    have left : Function.LeftInverse (M⁻¹).mulVec M.mulVec := fun x => by
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M unit,Matrix.one_mulVec]
    have right : Function.RightInverse (M⁻¹).mulVec M.mulVec := fun x => by
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M unit,Matrix.one_mulVec]
    exact ⟨left.injective,right.surjective⟩
  have eq : (pivot F i u) ∘ (coeffsOf R (d i)).symm =
      ⇑((proj (splitRows R u)).comp (frameLin F i)) := by
    funext x
    simp [pivot]
  rw [← eq]
  exact bij.comp (coeffsOf R (d i)).symm.bijective

/-- Choose a nonvanishing minor in each special frame using the fact that
the rows separate all vectors of coefficients. -/
theorem special_pivot (y : Target K α β d) (i : ι) (hi : Function.Injective (frame y i)) :
    ∃ u : Unit ⊕ Fin (d i) ↪ α ⊕ β,
      Function.Injective ((proj (splitRows K u)).comp (frameLin y i)) := by
  let f : (α ⊕ β) → K × (Fin (d i) → K) →ₗ[K] K := fun t => {
    toFun := fun x => coord (frame y i x) t
    map_add' := fun x z => by rw [map_add]; exact coord_add K _ _ _
    map_smul' := fun c x => by rw [map_smul]; exact coord_smul K _ _ _ }
  have sep (x : K × (Fin (d i) → K)) (h : ∀ j, f j x = 0) : x = 0 := by
    apply hi
    rw [map_zero]
    exact Prod.ext (funext fun a => h (.inl a)) (funext fun b => h (.inr b))
  have rank : finrank K (K × (Fin (d i) → K)) = Fintype.card (Unit ⊕ Fin (d i)) := by
    simp [finrank_prod]
  obtain ⟨u,hu⟩ := separating_subfamily f sep rank
  refine ⟨u,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro x hx
  exact hu x (fun j => congrFun hx j)

/-- Over any local test ring with a map to a field reflecting units,
the columns of each independent special frame span a Grassmannian point. -/
theorem frame_planes (ρ : R →+* K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (F : Target R α β (fun i => Fintype.card β - a i))
    (hi : ∀ i, Function.Injective (frame (targetMap ρ F) i)) :
    ∃ D : Inputs R α β (Model.inputRanks α β a),
      ∀ i, (D i).toSubmodule = LinearMap.range (frameLin F i) := by
  classical
  let d := fun i => Fintype.card β - a i
  choose u hu using fun i => special_pivot (targetMap ρ F) i (hi i)
  have hp := fun i => lift_pivot ρ hρ F i (u i) (hu i)
  have hr : Model.inputRanks α β a = fun i => Fintype.card ↥((Set.range (u i))ᶜ) := by
    funext i
    rw [Fintype.card_compl_set, ← Fintype.card_congr (Equiv.ofInjective _ (u i).injective)]
    simp only [Model.inputRanks, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  rw [hr]
  exact ⟨fun i => point (splitRows R (u i)) (Pi.basisFun R _)
    (ofFrame _ (frameLin F i) (hp i)), fun i => point_ofFrame_toSubmodule _ _ _ _⟩

/-- A single actual family interpolates the field point and every
generalization, including when the special field strictly contains
the residue field. -/
theorem frame_family (hk : 0 < Fintype.card α) (ρ : R →+* K)
    (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (F : Target R α β (fun i => Fintype.card β - a i))
    (hi : ∀ i, Function.Injective (frame (targetMap ρ F) i)) :
    ∃ D : Inputs R α β (Model.inputRanks α β a), ∀ (E : Type u) [Field E] (φ : R →+* E),
      ∃ inj, inputPoints (targetMap φ F) inj = mapInputs φ D := by
  obtain ⟨D,span⟩ := frame_planes ρ hρ F hi
  refine ⟨D,?_⟩
  intro E _ φ
  have hj := frame_lift_injective hk φ D F span
  exact ⟨hj,(map_inputFrame φ D F span _ hj rfl).symm⟩

end Schubert.Reindex
