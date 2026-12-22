module

public import Schubert.HeightOneColumns
public import Schubert.HeightOneTest
public import Schubert.ReducedIncidence

@[expose] public section

/-! # Principal relations on frames bound codimension on the base

Even if the prescribed frame is only defined over an extension of the
residue field, its image in the product of Grassmannians has codimension
at most one. No finiteness or ramification estimate enters this argument.
-/

noncomputable section
namespace Schubert.Relative
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Global FrameMap Intrinsic
open Elimination FrameInputs Reindex IsLocalRing
universe u
variable (k : Type u) [Field k] {K S α β ι : Type u} [Field K] [Algebra k K] [CommRing S]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem principal_test_factor [Algebra k S] (ρ : S →ₐ[k] K)
    (sur : Function.Surjective ρ) (unit : ∀ r, ρ r ≠ 0 → IsUnit r)
    (D : Inputs S α β (Model.inputRanks α β a))
    (y : Target K α β (fun i => Fintype.card β - a i))
    (inj : ∀ i, Function.Injective (frame y i))
    (e : mapInputs ρ.toRingHom D = inputPoints y inj)
    (hy : Principal k (tEquiv (a := a) y)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsLocalRing A) (_ : Algebra k A)
      (φ : A →ₐ[k] S) (C : Inputs A α β (Model.inputRanks α β a)),
      mapInputs φ.toRingHom C = D ∧ (∀ r, ρ (φ r) ≠ 0 → IsUnit r) ∧
      (maximalIdeal A).height ≤ 1 := by
  obtain ⟨F,hF,mem⟩ := lift_prescribed_frame ρ.toRingHom sur D y inj e
  have h : Principal k (ρ ∘ tEquiv (a := a) F) := by
    rw [← hF,Descent.tEquiv_targetMap] at hy
    exact hy
  obtain ⟨A,_,_,_,φ,z,hz,hu,dim⟩ := principal_factor ρ unit _ h
  let G := (tEquiv (a := a) (α := α) (β := β)).symm z
  have hg : targetMap φ.toRingHom G = F := by
    apply (tEquiv (a := a)).injective
    rw [Descent.tEquiv_targetMap,show tEquiv (a := a) G = z from LinearEquiv.apply_symm_apply _ _]
    exact hz
  have red : targetMap (ρ.comp φ).toRingHom G = y := by
    change targetMap ρ.toRingHom (targetMap φ.toRingHom G) = y
    rw [hg,hF]
  obtain ⟨C,span⟩ := frame_planes (ρ.comp φ).toRingHom hu G (red.symm ▸ inj)
  refine ⟨A,inferInstance,inferInstance,inferInstance,φ,C,?_,hu,dim⟩
  funext i
  apply Atlas.grass_eq_of_le
  rw [frame_lift_range φ.toRingHom C G span i,hg]
  exact mem i

/-- A frame with a principal ideal of polynomial relations cannot
represent a point of codimension two or more on the input scheme. -/
theorem principal_coheight
    (y : Target K α β (fun i => Fintype.card β - a i))
    (inj : ∀ i, Function.Injective (frame y i))
    (hy : Principal k (tEquiv (a := a) y)) :
    Order.coheight (input k (a := a) (inputPoints y inj) (closedPoint K)) ≤ 1 := by
  apply ThreePoints.coheight_test
  intro S _ _ g σ sur unit e
  obtain ⟨_,D,rfl⟩ := input_test k g
  have he := congrArg (fun u : Spec ↧K ⟶ Base k α β a => u ≫ prod.fst) e
  rw [Category.assoc,input,input,prod.lift_fst,prod.lift_fst,← Spec.map_comp,Spec.map_inj] at he
  let ρ : S →ₐ[k] K := { σ with
    commutes' := fun r => congrArg (fun u : CommRingCat.of k ⟶ CommRingCat.of K => u.hom r) he }
  have eq : mapInputs ρ.toRingHom D = inputPoints y inj := by
    change Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ _ = _ at e
    rw [input_natural] at e
    have h := congrArg (fun u : Spec ↧K ⟶ Base k α β a => u ≫ down k α β a) e
    rw [input_down,input_down] at h
    exact ((problem α β a).target _).symm.injective h
  obtain ⟨A,_,_,_,φ,C,hC,hu,dim⟩ := principal_test_factor k ρ sur unit D y inj eq hy
  refine ⟨A,inferInstance,inferInstance,Spec.map (CommRingCat.ofHom φ.toRingHom),
    input k (a := a) C,?_,?_,dim⟩
  · rw [input_natural,hC]
  · have h : IsLocalHom (CommRingCat.ofHom φ.toRingHom).hom :=
      ⟨fun r hr => hu r ((show IsUnit (φ r) from hr).map ρ).ne_zero⟩
    exact Spec_closedPoint

end Schubert.Relative
