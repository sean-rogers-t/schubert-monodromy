module

public import Schubert.DenseSection

@[expose] public section

/-!
# Spreading a dominant generic section

An integral separated family admitting a dominant section at the
generic point is an isomorphism over a dense open. This gives an
isomorphism for the given projection itself.
-/

noncomputable section
namespace Schubert.RedClosure
open CategoryTheory AlgebraicGeometry

universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f]

theorem restrict_iso [AlgebraicGeometry.IsReduced X] (U : Y.Opens)
    (g : U.toScheme ⟶ X) [IsDominant g] (fac : g ≫ f = U.ι) :
    IsIso (f ∣_ U) := by
  let W := f ⁻¹ᵁ U
  have le : Set.range g ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change (g ≫ f) x ∈ U
    rw [fac]
    exact x.property
  let j := IsOpenImmersion.lift W.ι g le
  have hj : j ≫ W.ι = g := IsOpenImmersion.lift_fac _ _ _
  let : IsDominant (j ≫ W.ι) := by rw [hj]; infer_instance
  let := dominant_left j W.ι
  have r : j ≫ f ∣_ U = 𝟙 _ := by
    rw [← cancel_mono U.ι,Category.id_comp,Category.assoc,morphismRestrict_ι,← Category.assoc,hj,fac]
  have l : f ∣_ U ≫ j = 𝟙 _ := by
    rw [← cancel_mono W.ι,Category.id_comp]
    apply ext_of_isDominant_of_isSeparated f _ j
    · rw [← Category.assoc,← Category.assoc,r,Category.id_comp]
    · rw [Category.assoc,Category.assoc,← Category.assoc j,hj,fac,morphismRestrict_ι]
  exact ⟨j,l,r⟩

variable [IsIntegral X] [IsIntegral Y]

theorem generic_iso [LocallyOfFiniteType f] (v : Spec Y.functionField ⟶ X)
    [IsDominant v] (fac : v ≫ f = Y.fromSpecStalk (genericPoint Y)) :
    ∃ U : Y.Opens, genericPoint Y ∈ U ∧ Dense (U : Set Y) ∧ IsIso (f ∣_ U) := by
  obtain ⟨U,hU,g,hg,gg⟩ := spread_out_of_isGermInjective' (𝟙 Y) f v
    (fac.trans (Category.comp_id _).symm)
  let : IsDominant (U.fromSpecStalkOfMem (genericPoint Y) hU ≫ g) := by
    rw [← hg]
    infer_instance
  let := IsDominant.of_comp (U.fromSpecStalkOfMem _ hU) g
  exact ⟨U,hU,U.isOpen.dense ⟨_,hU⟩,restrict_iso f U g (gg.trans (Category.comp_id _))⟩

end Schubert.RedClosure
