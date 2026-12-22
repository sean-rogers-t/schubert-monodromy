module

public import Schubert.EtaleTestFlat

@[expose] public section

/-! # From local tests to the scheme-theoretic étale locus

The finite presentation hypothesis makes the étale locus open.
Field extensions are arbitrary.
-/

noncomputable section
namespace Schubert.Witness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u
variable {T A K : Type u} [CommRing T] [CommRing A] [Field K]

variable (k : Type u) [Field k] [Algebra k K]

theorem principal_over_extension [Algebra T A] (ξ : A →+* K) (base : k →+* T)
    (hx : ∀ r, ξ (algebraMap T A (base r)) = algebraMap k K r) (fp : (algebraMap T A).FinitePresentation)
    (lifts : LocalLiftsAt (Spec.map (CommRingCat.ofHom (algebraMap T A)))
      (Spec.map (CommRingCat.ofHom ξ))) :
    ∃ (W : Scheme.{u}) (j : W ⟶ Spec ↧A), IsOpenImmersion j ∧
      Set.range (Spec.map (CommRingCat.ofHom ξ)) ⊆ Set.range j ∧
      Etale (j ≫ Spec.map (CommRingCat.ofHom (algebraMap T A))) := by
  have : (RingHom.ker ξ).IsPrime := RingHom.ker_isPrime ξ
  have : Algebra.FinitePresentation T A := RingHom.finitePresentation_algebraMap.mp fp
  let : Algebra k T := base.toAlgebra
  let E : T →ₐ[k] K := { ξ.comp (algebraMap T A) with commutes' := hx }
  let L : T ⊗[k] K →ₐ[k] K := Algebra.TensorProduct.lift E (AlgHom.id k K) (fun _ _ => Commute.all _ _)
  let i : K →+* T ⊗[k] K := Algebra.TensorProduct.includeRight.toRingHom
  have hf (r : T) : L (algebraMap T (T ⊗[k] K) r) = ξ (algebraMap T A r) := by
    change L (r ⊗ₜ[k] (1 : K)) = _
    dsimp only [L]
    rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    rfl
  have hg (r : K) : L (i r) = r := by
    change L ((1 : T) ⊗ₜ[k] r) = _
    dsimp only [L]
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    rfl
  have : Algebra.IsEtaleAt T (RingHom.ker ξ) :=
    etaleAt_of_local_lifts_flat ξ i L.toRingHom hf hg lifts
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

theorem affine_over_extension {B C : CommRingCat.{u}} (g : B ⟶ C)
    (v : Spec ↧K ⟶ Spec C) (lifts : LocalLiftsAt (Spec.map g) v)
    (base : Spec B ⟶ Spec ↧k) (hx : v ≫ Spec.map g ≫ base = Spec.map (CommRingCat.ofHom (algebraMap k K))) (fp : g.hom.FinitePresentation) :
    ∃ (W : Scheme.{u}) (j : W ⟶ Spec C), IsOpenImmersion j ∧
      Set.range v ⊆ Set.range j ∧ Etale (j ≫ Spec.map g) := by
  let : Algebra B C := g.hom.toAlgebra
  obtain ⟨ξ,rfl⟩ := Spec.map_surjective v
  obtain ⟨b,rfl⟩ := Spec.map_surjective base
  have h := congrArg Spec.preimage hx
  rw [Spec.preimage_comp, Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map,Spec.preimage_map,
    Spec.preimage_map] at h
  exact principal_over_extension k ξ.hom b.hom (fun r => congrArg (fun t => t r) h) fp lifts

variable {X Y : Scheme.{u}}

theorem etale_over_extension (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    (x : Spec ↧K ⟶ X) (lifts : LocalLiftsAt f x) (base : Y ⟶ Spec ↧k)
    (hx : x ≫ f ≫ base = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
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
  have kpt : v ≫ Spec.map (f.appLE U V le) ≫ hU.fromSpec ≫ base = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [← Category.assoc (Spec.map _),sq,Category.assoc,← Category.assoc,hvx,hx]
  obtain ⟨W,j,hj,mem,et⟩ :=
    affine_over_extension k (f.appLE U V le) v local_test _ kpt (f.finitePresentation_appLE hU hV le)
  refine open_of_chart f x (j ≫ hV.fromSpec) ?_ ?_
  · rintro _ ⟨q,rfl⟩
    obtain ⟨t,ht⟩ := mem ⟨q,rfl⟩
    refine ⟨t,?_⟩
    rw [Scheme.Hom.comp_apply,ht,← Scheme.Hom.comp_apply,hvx]
  · rw [Category.assoc,← sq,← Category.assoc]
    infer_instance

end Schubert.Witness
