module

public import Schubert.WitnessPassage
public import Schubert.WitnessEtaleAt

@[expose] public section

/-! # From local tests to the scheme-theoretic étale locus

The point is rational over the field of the target geometry. This
hypothesis produces an augmentation in the local ring argument.
-/

noncomputable section
namespace Schubert.Witness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {T A K : Type u} [CommRing T] [CommRing A] [Field K]

theorem principal_neighborhood [Algebra T A] (ξ : A →+* K) (base : K →+* T)
    (hx : ∀ r, ξ (algebraMap T A (base r)) = r) (fp : (algebraMap T A).FinitePresentation)
    (lifts : LocalLiftsAt (Spec.map (CommRingCat.ofHom (algebraMap T A)))
      (Spec.map (CommRingCat.ofHom ξ))) :
    ∃ (W : Scheme.{u}) (j : W ⟶ Spec ↧A), IsOpenImmersion j ∧
      Set.range (Spec.map (CommRingCat.ofHom ξ)) ⊆ Set.range j ∧
      Etale (j ≫ Spec.map (CommRingCat.ofHom (algebraMap T A))) := by
  have : (RingHom.ker ξ).IsPrime := RingHom.ker_isPrime ξ
  have : Algebra.FinitePresentation T A := RingHom.finitePresentation_algebraMap.mp fp
  have : Algebra.IsEtaleAt T (RingHom.ker ξ) := etaleAt_of_local_lifts ξ base hx lifts
  obtain ⟨a,ha,h⟩ := Algebra.exists_etale_of_isEtaleAt (R := T) (RingHom.ker ξ)
  let L := Localization.Away a
  let j := Spec.map (CommRingCat.ofHom (algebraMap A L))
  refine ⟨Spec ↧L, j, IsOpenImmersion.of_isLocalization a, ?_, ?_⟩
  · have hu : IsUnit (ξ a) := isUnit_iff_ne_zero.mpr ha
    let ψ : L →+* K := IsLocalization.Away.lift a hu
    have eq : Spec.map (CommRingCat.ofHom ψ) ≫ j = Spec.map (CommRingCat.ofHom ξ) := by
      rw [← Spec.map_comp,Spec.map_inj]
      exact CommRingCat.hom_ext (RingHom.ext (IsLocalization.Away.lift_eq a hu))
    rw [← eq]
    rintro _ ⟨p,rfl⟩
    exact ⟨Spec.map (CommRingCat.ofHom ψ) p,rfl⟩
  · have eq : j ≫ Spec.map (CommRingCat.ofHom (algebraMap T A)) =
        Spec.map (CommRingCat.ofHom (algebraMap T L)) := by
      rw [← Spec.map_comp,Spec.map_inj]
      exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq T A L).symm
    rw [eq]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr h)

theorem affine_neighborhood {B C : CommRingCat.{u}} (g : B ⟶ C)
    (v : Spec ↧K ⟶ Spec C) (lifts : LocalLiftsAt (Spec.map g) v)
    (base : Spec B ⟶ Spec ↧K) (hx : v ≫ Spec.map g ≫ base = 𝟙 _) (fp : g.hom.FinitePresentation) :
    ∃ (W : Scheme.{u}) (j : W ⟶ Spec C), IsOpenImmersion j ∧
      Set.range v ⊆ Set.range j ∧ Etale (j ≫ Spec.map g) := by
  let : Algebra B C := g.hom.toAlgebra
  obtain ⟨ξ,rfl⟩ := Spec.map_surjective v
  obtain ⟨b,rfl⟩ := Spec.map_surjective base
  have h := congrArg Spec.preimage hx
  rw [Spec.preimage_comp, Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map,Spec.preimage_map,
    Spec.preimage_id] at h
  exact principal_neighborhood ξ.hom b.hom (fun r => congrArg (fun t => t r) h) fp lifts

variable {X Y : Scheme.{u}}

/-- A principal neighborhood in an affine chart gives an open in X. -/
theorem open_of_chart (f : X ⟶ Y) (x : Spec ↧K ⟶ X)
    {W : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j]
    (mem : Set.range x ⊆ Set.range j) (et : Etale (j ≫ f)) :
    ∃ U : X.Opens, Set.range x ⊆ U ∧ Etale (U.ι ≫ f) := by
  let U := j.opensRange
  have eq : Set.range U.ι = Set.range j := U.range_ι
  let e := IsOpenImmersion.isoOfRangeEq U.ι j eq
  have fac : e.hom ≫ j = U.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine ⟨U,mem,?_⟩
  rw [← fac,Category.assoc]
  infer_instance

theorem etale_neighborhood (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    (x : Spec ↧K ⟶ X) (lifts : LocalLiftsAt f x) (base : Y ⟶ Spec ↧K)
    (hx : x ≫ f ≫ base = 𝟙 _) :
    ∃ U : X.Opens, Set.range x ⊆ U ∧ Etale (U.ι ≫ f) := by
  let p := IsLocalRing.closedPoint K
  obtain ⟨_,⟨U,hU,rfl⟩,hu,_⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f (x p))) isOpen_univ
  obtain ⟨_,⟨V,hV,rfl⟩,hv,le : V ≤ f ⁻¹ᵁ U⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hu (f ⁻¹ᵁ U).isOpen
  have sub : Set.range x ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec,Set.range_subset_iff]
    intro q
    rw [Subsingleton.elim q p]
    exact hv
  have : IsOpenImmersion hV.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hV
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  let v := IsOpenImmersion.lift hV.fromSpec x sub
  have hvx : v ≫ hV.fromSpec = x := IsOpenImmersion.lift_fac _ _ _
  have sq := hU.SpecMap_appLE_fromSpec f hV le
  have local_test := local_lifts_restrict lifts hV.fromSpec hU.fromSpec _ sq v hvx
  have kpt : v ≫ Spec.map (f.appLE U V le) ≫ hU.fromSpec ≫ base = 𝟙 _ := by
    rw [← Category.assoc (Spec.map _),sq,Category.assoc,← Category.assoc,hvx,hx]
  obtain ⟨W,j,hj,mem,et⟩ :=
    affine_neighborhood (f.appLE U V le) v local_test _ kpt (f.finitePresentation_appLE hU hV le)
  refine open_of_chart f x (j ≫ hV.fromSpec) ?_ ?_
  · rintro _ ⟨q,rfl⟩
    obtain ⟨t,ht⟩ := mem ⟨q,rfl⟩
    refine ⟨t,?_⟩
    rw [Scheme.Hom.comp_apply,ht,← Scheme.Hom.comp_apply,hvx]
  · rw [Category.assoc,← sq,← Category.assoc]
    infer_instance

end Schubert.Witness
