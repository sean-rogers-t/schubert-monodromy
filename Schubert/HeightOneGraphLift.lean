module

public import Schubert.HeightOneGraphData

@[expose] public section

/-! # Graph and marked coefficient lifts with a prescribed reduction -/

noncomputable section
namespace Schubert.Divisorial
open Module Global Descent FrameMap FrameInputs Intrinsic GrassIncidence Reindex
open Parametric GrassGraph Matrix

universe u
variable {α β ι R K : Type u} [CommRing R] [Field K] [Fintype α] [Fintype β] {a : ι → ℕ}
    (ρ : R →+* K) (sur : Function.Surjective ρ) (hu : ∀ r, ρ r ≠ 0 → IsUnit r)

include sur hu in
/-- A graph over the residue field lifts to a graph over the original
ring. The pivot matrix reduces to the identity in this chart. -/
theorem lift_solution (P : Plane R α β (Fintype.card β)) (X : Matrix β α K)
    (h : mapPlane ρ P = H X) :
    ∃ Y : Matrix β α R, P = H Y ∧ Y.map ρ = X := by
  classical
  let v : α → Global.Space K α β := fun i => (Pi.single i 1,X *ᵥ Pi.single i 1)
  choose w mem red using fun i => lift_vector ρ sur P (v i) (by
    rw [h,mem_H])
  let u : α ↪ α ⊕ β := ⟨Sum.inl,Sum.inl_injective⟩
  let e := LinearEquiv.refl R (Global.Space R α β)
  have hi : Function.Injective ((proj (splitRows K u)).comp (columns (mapAmbient ρ ∘ w))) := by
    have eq : (proj (splitRows K u)).comp (columns (mapAmbient ρ ∘ w)) = LinearMap.id := by
      apply (Pi.basisFun K α).ext
      intro j
      rw [LinearMap.comp_apply,Pi.basisFun_apply,columns_single,Function.comp_apply,red]
      rfl
    rw [eq]
    exact Function.injective_id
  have bij : Function.Bijective ((proj e).comp (columns w)) :=
    columns_lift_pivot ρ hu w u hi
  let M := ofFrame e (columns w) bij
  let Y := M.toMatrix'
  have he : Y.mulVecLin = M := by simp [Y]
  have py : P = H Y := by
    symm
    apply Atlas.grass_eq_of_le
    rw [H,he,point_ofFrame_toSubmodule,columns_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem i
  refine ⟨Y,py,H_injective ?_⟩
  have ext : mapPlane ρ (H Y) = H (Y.map ρ) := Grassmannian.ext (extends_H ρ Y)
  rw [← ext,← py,h]

include sur hu in
/-- Lift a normalized mark in an already chosen lifted input frame.
The first coefficient reduces to one, so its inverse exists. -/
theorem lift_normalized_mark {d : ι → ℕ} (i : ι) (F : Target R α β d) (L : Line R α β)
    (hl : L.toSubmodule ≤ LinearMap.range (frameLin F i))
    (inj : Function.Injective (frame (targetMap ρ F) i)) (t : Fin (d i) → K)
    (e : frameLin (targetMap ρ F) i (1,-t) ∈ (mapPlane ρ L).toSubmodule) :
    ∃ l : Fin (d i) → R, ρ ∘ l = t ∧ frameLin F i (1,-l) ∈ L.toSubmodule := by
  obtain ⟨v,hv,ev⟩ := lift_vector ρ sur L _ e
  obtain ⟨⟨b,c⟩,eq⟩ := hl hv
  subst v
  have coeff : (ρ b,ρ ∘ c) = (1,-t) := inj ((frameLin_map ρ F i b c).trans ev)
  have hb : ρ b = 1 := congrArg Prod.fst coeff
  have hc : ρ ∘ c = -t := congrArg Prod.snd coeff
  obtain ⟨u,hu'⟩ := hu b (by rw [hb]; exact one_ne_zero)
  let r : R := ↑(u⁻¹)
  have inv : r * b = 1 := by rw [← hu']; exact Units.inv_mul u
  have hr : ρ r = 1 := by simpa [hb] using congrArg ρ inv
  refine ⟨-(r • c),?_,?_⟩
  · funext j
    have cj : ρ (c j) = -t j := congrFun hc j
    simp only [Function.comp_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,map_neg,map_mul,hr,cj,
      one_mul,neg_neg]
  · have e' : (1,- -(r • c)) = r • (b,c) := Prod.ext inv.symm (neg_neg _)
    rw [e',map_smul]
    exact L.toSubmodule.smul_mem _ hv

end Schubert.Divisorial
