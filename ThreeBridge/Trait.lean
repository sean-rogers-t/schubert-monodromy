module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
# A finite normal algebra over a base stalk

Adapted from the general pullback and stalk arguments of Schubert.TraitChart
and Schubert.TraitNormal. Finiteness is needed only after pullback to the
base stalk. This includes the case where the given map is already finite.
The algebra represents the entire pullback, keeping every point over the
closed and generic points of the trait.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}

abbrev Ring {Y : Scheme.{u}} (b : Y) := (Y.presheaf.stalk b).carrier

/-- The two maps in the cartesian square. -/
structure Chart (f : X ⟶ Y) (b : Y) (S : Type u) [CommRing S] [Algebra (Ring b) S] where
  j : Spec ↧S ⟶ X
  pb : IsPullback j (Spec.map (CommRingCat.ofHom (algebraMap (Ring b) S))) f (Y.fromSpecStalk b)

theorem affine (f : X ⟶ Y) (b : Y)
    [IsFinite (pullback.snd f (Y.fromSpecStalk b))] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra (Ring b) S),
      Module.Finite (Ring b) S ∧ Nonempty (Chart f b S) := by
  let r := Y.fromSpecStalk b
  let P := pullback f r
  let g := pullback.snd f r
  have : IsAffine P := isAffine_of_isAffineHom g
  let i := P.isoSpec.symm
  let u := Spec.preimage (i.hom ≫ g)
  let S := Γ(P,⊤)
  have hu : Spec.map u = i.hom ≫ g := Spec.map_preimage _
  let : Algebra (Ring b) S := u.hom.toAlgebra
  refine ⟨S,inferInstance,inferInstance,?_,⟨i.hom ≫ pullback.fst f r,?_⟩⟩
  · apply (IsFinite.SpecMap_iff u).mp
    rw [hu]; infer_instance
  · change IsPullback _ (Spec.map u) f r
    rw [hu]
    exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc,Category.assoc,pullback.condition]⟩
      i rfl rfl

namespace Chart
variable {S : Type u} [CommRing S] [Algebra (Ring b) S] (C : Chart f b S)

instance : IsPreimmersion C.j := MorphismProperty.of_isPullback C.pb.flip inferInstance

theorem over (t : Spec ↧S) : f (C.j t) ⤳ b := by
  change (C.j ≫ f) t ∈ {y : Y | y ⤳ b}
  rw [C.pb.w,← Scheme.range_fromSpecStalk]
  exact Set.mem_range_self _

include C in
theorem lift_local (x : X) (h : f x ⤳ b) :
    ∃ g : Spec (X.presheaf.stalk x) ⟶ Spec ↧S, g ≫ C.j = X.fromSpecStalk x := by
  have eq : X.fromSpecStalk x ≫ f =
      Spec.map (f.stalkMap x) ≫ Spec.map (Y.presheaf.stalkSpecializes h) ≫ Y.fromSpecStalk b := by
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk,Scheme.SpecMap_stalkMap_fromSpecStalk]
  exact ⟨C.pb.lift _ _ (by rw [Category.assoc]; exact eq),C.pb.lift_fst _ _ _⟩

theorem onto (x : X) (h : f x ⤳ b) : ∃ t : Spec ↧S, C.j t = x := by
  obtain ⟨g,e⟩ := C.lift_local x h
  refine ⟨g (closedPoint _),?_⟩
  exact (congrArg (fun u : Spec (X.presheaf.stalk x) ⟶ X => u (closedPoint _)) e).trans
    Scheme.fromSpecStalk_closedPoint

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

/-- A finite pullback of an integral normal cover over a DVR gives a finite
free normal domain, faithfully containing the base ring. -/
theorem finite_normal_chart (f : X ⟶ Y) (b : Y)
    [IsFinite (pullback.snd f (Y.fromSpecStalk b))] [IsIntegral X] [Surjective f]
    [IsDomain (Ring b)] [IsDiscreteValuationRing (Ring b)]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra (Ring b) S),
      Module.Finite (Ring b) S ∧ Module.Free (Ring b) S ∧ FaithfulSMul (Ring b) S ∧
      IsDomain S ∧ IsIntegrallyClosed S ∧ Nonempty (Chart f b S) := by
  obtain ⟨S, _, _, hfin, ⟨C⟩⟩ := affine f b
  have dom := C.domain
  have faith := C.faithful
  have : Module.IsTorsionFree (Ring b) S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨S, inferInstance, inferInstance, hfin, Module.free_of_finite_type_torsion_free',
    faith, dom, C.normal hn, ⟨C⟩⟩

end ThreePlane.Trait
