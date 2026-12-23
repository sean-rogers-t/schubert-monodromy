module

public import ThreeBridge.Factor
public import ThreeBridge.LocalTrait

/-!
# One affine parameter family for the closed stalks of a finite trait chart

The projection from a cartesian chart to the original scheme is a
monomorphism. A factorization of the source stalk through a parameter
scheme therefore induces a factorization of the affine localization.
This argument only uses maximal ideals of the chart algebra.
-/

@[expose] public section
noncomputable section
namespace ThreePlane

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
variable {S D : Type u} [CommRing S] [CommRing D] {X Y : Scheme.{u}}

namespace Factor

/-- All localizations at maximal ideals factor through one affine scheme.
Neither the source nor the affine algebra is assumed reduced. -/
theorem factors_of_mono (u : Spec ↧S ⟶ X) [Mono u]
    (j : Spec ↧D ⟶ X) (i : Spec ↧D ⟶ Spec ↧S) (hi : i ≫ u = j)
    (fac : ∀ (t : PrimeSpectrum S) (_ : t.asIdeal.IsMaximal),
      ∃ l : Spec (X.presheaf.stalk (u t)) ⟶ Spec ↧D,
        l ≫ j = X.fromSpecStalk (u t)) :
    LocalFactors (Spec.preimage i).hom := by
  intro q hq
  let t : PrimeSpectrum S := ⟨q,hq.isPrime⟩
  obtain ⟨l,hl⟩ := fac t hq
  let z := Spec.map (u.stalkMap t) ≫ l
  have hz : z ≫ i = (Spec ↧S).fromSpecStalk t := by
    apply (cancel_mono u).mp
    rw [Category.assoc, hi]
    unfold z
    rw [Category.assoc, hl]
    exact Scheme.SpecMap_stalkMap_fromSpecStalk u (x := t)
  have hh : Spec.preimage i ≫ Spec.preimage z = StructureSheaf.toStalk S t := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, hz]
    exact Spec.fromSpecStalk_eq' ↧S t
  let g := Spec.preimage z ≫ (Spec.stalkIso ↧S t).hom
  refine ⟨g.hom, RingHom.ext fun s => ?_⟩
  change (Spec.stalkIso ↧S t).hom.hom ((Spec.preimage i ≫ Spec.preimage z).hom s) = _
  rw [hh]
  exact (StructureSheaf.stalkIso S t).symm.commutes s

/-- The domain and normality test works for any affine monomorphism. -/
theorem normal_of_mono [IsDomain D] [IsIntegrallyClosed D] (u : Spec ↧S ⟶ X) [Mono u]
    (j : Spec ↧D ⟶ X) (i : Spec ↧D ⟶ Spec ↧S) (hi : i ≫ u = j)
    (fac : ∀ (t : PrimeSpectrum S) (_ : t.asIdeal.IsMaximal),
      ∃ l : Spec (X.presheaf.stalk (u t)) ⟶ Spec ↧D,
        l ≫ j = X.fromSpecStalk (u t)) :
    IsDomain S ∧ IsIntegrallyClosed S :=
  normal _ (factors_of_mono u j i hi fac)

end Factor

namespace Trait.Chart

variable {f : X ⟶ Y} {b : Y} [Algebra (Ring b) S] [Module.Finite (Ring b) S]
    (C : Chart f b S)

include C in
/-- A single parameter family reaching the local tests over b suffices.
For the map to the base it is enough to factor through the base stalk. -/
theorem normal_of_family [IsDomain D] [IsIntegrallyClosed D]
    (j : Spec ↧D ⟶ X) (r : Spec ↧D ⟶ Spec (Y.presheaf.stalk b))
    (over : j ≫ f = r ≫ Y.fromSpecStalk b)
    (fac : ∀ x : X, f x = b → ∃ l : Spec (X.presheaf.stalk x) ⟶ Spec ↧D,
      l ≫ j = X.fromSpecStalk x) :
    IsDomain S ∧ IsIntegrallyClosed S := by
  apply Factor.normal_of_mono C.j j (C.pb.lift j r over) (C.pb.lift_fst _ _ _)
  intro t ht
  exact fac _ (C.over_maximal t)

end Trait.Chart

namespace Trait

/-- Construct the whole finite chart without assuming that the incidence
source is integral or normal. The parameter family tests all source
stalks over the specified base point. -/
theorem finite_normal_chart_of_family (f : X ⟶ Y) (b : Y)
    [IsFinite (pullback.snd f (Y.fromSpecStalk b))] [Surjective f]
    [IsDomain (Ring b)] [IsDiscreteValuationRing (Ring b)]
    [IsDomain D] [IsIntegrallyClosed D]
    (j : Spec ↧D ⟶ X) (r : Spec ↧D ⟶ Spec (Y.presheaf.stalk b))
    (over : j ≫ f = r ≫ Y.fromSpecStalk b)
    (fac : ∀ x : X, f x = b → ∃ l : Spec (X.presheaf.stalk x) ⟶ Spec ↧D,
      l ≫ j = X.fromSpecStalk x) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra (Ring b) S),
      Module.Finite (Ring b) S ∧ Module.Free (Ring b) S ∧ FaithfulSMul (Ring b) S ∧
      IsDomain S ∧ IsIntegrallyClosed S ∧ Nonempty (Chart f b S) := by
  obtain ⟨S, _, _, hfin, ⟨C⟩⟩ := affine f b
  obtain ⟨dom, hn⟩ := C.normal_of_family j r over fac
  have faith := C.faithful
  have : Module.IsTorsionFree (Ring b) S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨S, inferInstance, inferInstance, hfin, Module.free_of_finite_type_torsion_free',
    faith, dom, hn, ⟨C⟩⟩

end Trait
end ThreePlane
