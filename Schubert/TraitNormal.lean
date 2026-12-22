module

public import Schubert.TraitChart

@[expose] public section

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}

namespace Chart
variable {S : Type u} [CommRing S] [Algebra (Ring b) S] (C : Chart f b S)

instance stalk_iso (t : Spec ↧S) : IsIso (C.j.stalkMap t) := by
  obtain ⟨g,e⟩ := C.lift_local _ (C.over t)
  have ht : g (closedPoint _) = t := by
    apply C.j.isEmbedding.injective
    exact (congrArg (fun u : Spec (X.presheaf.stalk (C.j t)) ⟶ X => u (closedPoint _)) e).trans
      Scheme.fromSpecStalk_closedPoint
  have hi : IsIso (Scheme.stalkClosedPointTo (g ≫ C.j)) := by
    rw [e,Scheme.stalkClosedPointTo_fromSpecStalk]
    infer_instance
  rw [Scheme.stalkClosedPointTo_comp] at hi
  have hh : Function.Injective (C.j.stalkMap (g (closedPoint _))).hom :=
    Function.Injective.of_comp (g := (C.j.stalkMap (g (closedPoint _))).hom)
      (f := (Scheme.stalkClosedPointTo g).hom)
      (@ConcreteCategory.bijective_of_isIso _ _ _ _ _ _ _ _ (C.j.stalkMap (g (closedPoint _)) ≫
        Scheme.stalkClosedPointTo g) hi).1
  rw [ht] at hh
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hh,C.j.stalkMap_surjective _⟩

include C in
theorem domain [IsIntegral X] [Surjective f] : IsDomain S := by
  obtain ⟨z,hz⟩ := f.surjective b
  obtain ⟨t,ht⟩ := C.onto (genericPoint X) (hz ▸ (genericPoint_specializes z).map f.continuous)
  have : IrreducibleSpace (Spec ↧S) := by
    apply (irreducibleSpace_def _).mpr
    apply IsGenericPoint.isIrreducible (x := t)
    rw [isGenericPoint_iff_specializes]
    intro p
    exact iff_of_true (C.j.isEmbedding.isInducing.specializes_iff.mp
      (ht.symm ▸ genericPoint_specializes (C.j p))) trivial
  have : ∀ u : Spec ↧S, _root_.IsReduced ((Spec ↧S).presheaf.stalk u) := by
    intro u
    exact isReduced_of_injective (asIso (C.j.stalkMap u)).inv.hom
      (ConcreteCategory.bijective_of_isIso _).1
  have := isReduced_of_isReduced_stalk (Spec ↧S)
  exact (affine_isIntegral_iff ↧S).mp (isIntegral_of_irreducibleSpace_of_isReduced _)

include C in
theorem normal [IsDomain S] (h : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsIntegrallyClosed S := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  let t : PrimeSpectrum S := ⟨p,hp.isPrime⟩
  have := C.stalk_iso t
  let e := asIso (C.j.stalkMap t) ≪≫ Spec.stalkIso ↧S t
  have := h (C.j t)
  exact IsIntegrallyClosed.of_equiv e.commRingCatIsoToRingEquiv

include C in
theorem faithful [IsDomain (Ring b)] [Surjective f] : FaithfulSMul (Ring b) S := by
  let u := algebraMap (Ring b) S
  let g := Spec.map (CommRingCat.ofHom u)
  have : Surjective g := MorphismProperty.of_isPullback C.pb inferInstance
  obtain ⟨t,ht⟩ := g.surjective ⟨⊥,inferInstance⟩
  apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
  rw [RingHom.injective_iff_ker_eq_bot]
  apply bot_unique
  intro x hx
  have e : Ideal.comap u t.asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal ht
  rw [← e]
  change u x ∈ t.asIdeal
  exact (show u x = 0 from hx).symm ▸ t.asIdeal.zero_mem

end Chart

end Schubert.Trait
