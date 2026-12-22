module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.LocalProperties.Basic

/-!
# Local ring tests for closed subschemes

Closed immersions can be compared on arbitrary local rings. The argument
uses the full kernel ideal on an affine test, so no reducedness hypothesis
or replacement of schemes by their supports is needed.
-/

@[expose] public section
noncomputable section
namespace Schubert.Global

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {X Z W T : Scheme.{u}} {R : CommRingCat.{u}}

set_option backward.isDefEq.respectTransparency false in
private lemma kernel_le_of_local_lifts (p : T ⟶ Spec R)
    (h : ∀ (S : CommRingCat.{u}) [IsLocalRing S] (φ : R ⟶ S),
      ∃ z : Spec S ⟶ T, z ≫ p = Spec.map φ) :
    p.ker ≤ Scheme.Hom.ker (𝟙 (Spec R)) := by
  apply Scheme.IdealSheafData.le_of_isAffine
  intro a ha
  suffices a = 0 by rw [this]; exact Ideal.zero_mem _
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1
  rw [map_zero]
  apply eq_zero_of_localization
  intro J hJ
  let S := CommRingCat.of (Localization.AtPrime J)
  let φ : R ⟶ S := CommRingCat.ofHom (algebraMap R (Localization.AtPrime J))
  obtain ⟨z, hz⟩ := h S φ
  have hk : p.ker ≤ (Spec.map φ).ker := hz ▸ z.le_ker_comp p
  have he : (Spec.map φ).appTop.hom a = 0 :=
    RingHom.mem_ker.mp ((Spec.map φ).ideal_ker_le _ (hk _ ha))
  change φ ((Scheme.ΓSpecIso R).hom a) = 0
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
  change (Scheme.ΓSpecIso S).hom ((Spec.map φ).appTop.hom a) = 0
  rw [he, map_zero]

/-- An affine test factors through a closed immersion if and only if
all its scalar changes to local rings factor. -/
theorem lift_closed_local_iff (i : Z ⟶ X) [IsClosedImmersion i] (y : Spec R ⟶ X) :
    (∃ z : Spec R ⟶ Z, z ≫ i = y) ↔
      ∀ (S : CommRingCat.{u}) [IsLocalRing S] (φ : R ⟶ S),
        ∃ z : Spec S ⟶ Z, z ≫ i = Spec.map φ ≫ y := by
  constructor
  · rintro ⟨z, rfl⟩ S _ φ
    exact ⟨Spec.map φ ≫ z, Category.assoc ..⟩
  · intro h
    have hk := kernel_le_of_local_lifts (pullback.fst y i) (by
      intro S _ φ
      obtain ⟨z, hz⟩ := h S φ
      exact ⟨pullback.lift (Spec.map φ) z hz.symm, pullback.lift_fst ..⟩)
    let l := IsClosedImmersion.lift (pullback.fst y i) (𝟙 _) hk
    refine ⟨l ≫ pullback.snd y i, ?_⟩
    rw [Category.assoc, ← pullback.condition, ← Category.assoc,
      IsClosedImmersion.lift_fac, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Test the factorization of a morphism with arbitrary scheme source
by precomposing with local ring points. -/
theorem lift_closed_local_scheme_iff (i : Z ⟶ X) [IsClosedImmersion i] (y : T ⟶ X) :
    (∃ z : T ⟶ Z, z ≫ i = y) ↔
      ∀ (S : CommRingCat.{u}) [IsLocalRing S] (s : Spec S ⟶ T),
        ∃ z : Spec S ⟶ Z, z ≫ i = s ≫ y := by
  constructor
  · rintro ⟨z, rfl⟩ S _ s
    exact ⟨s ≫ z, Category.assoc ..⟩
  · intro h
    let C := T.affineCover
    have lifts (k : C.I₀) : ∃ z : C.X k ⟶ Z, z ≫ i = C.f k ≫ y := by
      apply (lift_closed_local_iff i (T.affineCover.f k ≫ y)).mpr
      intro S _ φ
      rw [← Category.assoc]
      exact h S _
    choose z hz using lifts
    have agree (k l : C.I₀) :
        pullback.fst (C.f k) (C.f l) ≫ z k = pullback.snd (C.f k) (C.f l) ≫ z l := by
      apply (cancel_mono i).mp
      rw [Category.assoc, Category.assoc, hz, hz, pullback.condition_assoc]
    refine ⟨C.glueMorphisms z agree, C.hom_ext _ _ fun k ↦ ?_⟩
    rw [← Category.assoc, C.ι_glueMorphisms, hz]

/-- Equality of the local-ring subfunctors determines a closed subscheme
up to an isomorphism over its ambient scheme. -/
theorem iso_of_closed_local_iff (i : Z ⟶ X) (j : W ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (h : ∀ (S : CommRingCat.{u}) [IsLocalRing S] (x : Spec S ⟶ X),
      (∃ z : Spec S ⟶ Z, z ≫ i = x) ↔ ∃ w : Spec S ⟶ W, w ≫ j = x) :
    ∃ e : Z ≅ W, e.hom ≫ j = i := by
  obtain ⟨f, hf⟩ := (lift_closed_local_scheme_iff j i).mpr
    fun S _ z ↦ (h S _).mp ⟨z, rfl⟩
  obtain ⟨g, hg⟩ := (lift_closed_local_scheme_iff i j).mpr
    fun S _ w ↦ (h S _).mpr ⟨w, rfl⟩
  have fg : f ≫ g = 𝟙 Z := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hg, hf, Category.id_comp]
  have gf : g ≫ f = 𝟙 W := by
    apply (cancel_mono j).mp
    rw [Category.assoc, hf, hg, Category.id_comp]
  exact ⟨⟨f, g, fg, gf⟩, hf⟩

end Schubert.Global
