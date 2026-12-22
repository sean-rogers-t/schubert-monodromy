module

public import Schubert.TraitCoordinate

@[expose] public section

/-!
# Finite charts and their pullbacks to stalks

Over an affine neighborhood contained in the finite locus, pull the
whole source back once and keep its finite algebra S over A. At a
point y represented by p, the tensor 𝒪ᵧ ⊗[A] S is then a chart of the
whole morphism at y. The same tensor tests membership in the free locus.
-/

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct IsLocalRing

universe u
variable {X Y : Scheme.{u}} {A S : Type u} [CommRing A] [CommRing S]
    (f : X ⟶ Y) (j : Spec ↧A ⟶ Y)

theorem finite_chart [IsProper f] (h : Set.range j ⊆ ProperOpen.finiteOpen f) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra A S), Module.Finite A S ∧
      ∃ g : Spec ↧S ⟶ X, IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap A S))) f j := by
  let P := pullback f j
  let q := pullback.snd f j
  have : IsFinite q := by
    apply (ProperOpen.finiteOpen_eq_top_iff q).mp
    rw [ProperOpen.finiteOpen_pullback]
    exact top_le_iff.mp fun x _ => h (Set.mem_range_self x)
  have : IsAffine P := isAffine_of_isAffineHom q
  let i := P.isoSpec.symm
  let u := Spec.preimage (i.hom ≫ q)
  let S := Γ(P,⊤)
  have hu : Spec.map u = i.hom ≫ q := Spec.map_preimage _
  let : Algebra A S := u.hom.toAlgebra
  refine ⟨S,inferInstance,inferInstance,?_,i.hom ≫ pullback.fst f j,?_⟩
  · apply (IsFinite.SpecMap_iff u).mp
    rw [hu]
    infer_instance
  · change IsPullback _ (Spec.map u) f j
    rw [hu]
    exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc,Category.assoc,pullback.condition]⟩
      i rfl rfl

theorem affine_stalk [IsOpenImmersion j] (t : PrimeSpectrum A) :
    ∃ (_ : Algebra A (Ring (j t))), IsLocalization.AtPrime (Ring (j t)) t.asIdeal ∧
      Spec.map (CommRingCat.ofHom (algebraMap A (Ring (j t)))) ≫ j =
      Y.fromSpecStalk (j t) := by
  have hj : IsIso (j.stalkMap t) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f:=j)).mp inferInstance).2 t
  let iso := asIso (j.stalkMap t)
  let e := iso.commRingCatIsoToRingEquiv.symm
  let : Algebra A ((Spec ↧A).presheaf.stalk t) := StructureSheaf.stalkAlgebra A t
  have : IsLocalization.AtPrime (↑((Spec ↧A).presheaf.stalk t)) t.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk A t
  let : Algebra A (Ring (j t)) := (e.toRingHom.comp (StructureSheaf.toStalk A t).hom).toAlgebra
  let E : ((Spec ↧A).presheaf.stalk t) ≃ₐ[A] (Ring (j t)) :=
    { e with
      map_smul' := fun a x => by
        change e (a • x) = a • e x
        rw [Algebra.smul_def,Algebra.smul_def,map_mul]
        rfl }
  refine ⟨inferInstance,IsLocalization.isLocalization_of_algEquiv _ E,?_⟩
  change Spec.map (StructureSheaf.toStalk A t ≫ iso.inv) ≫ j = _
  erw [Spec.map_comp,Category.assoc,← Spec.fromSpecStalk_eq' ↧A t,
    ← Scheme.SpecMap_stalkMap_fromSpecStalk,← Category.assoc,← Spec.map_comp,
    show j.stalkMap t ≫ iso.inv = 𝟙 _ from iso.hom_inv_id,Spec.map_id,Category.id_comp]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem chart_tensor [Algebra A S] (g : Spec ↧S ⟶ X)
    (sq : IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap A S))) f j)
    (t : PrimeSpectrum A) [Algebra A (Ring (j t))]
    (fac : Spec.map (CommRingCat.ofHom (algebraMap A (Ring (j t)))) ≫ j =
      Y.fromSpecStalk (j t)) :
    Nonempty (Chart f (j t) (Ring (j t) ⊗[A] S)) := by
  let R := Ring (j t)
  have left := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout A R S (R ⊗[A] S))).flip
  have pb := left.paste_horiz sq
  rw [fac] at pb
  exact ⟨⟨_,pb⟩⟩

end Schubert.Trait
