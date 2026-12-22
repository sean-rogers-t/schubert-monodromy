module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk

@[expose] public section

/-! # Detecting reducedness by local test rings

Factoring just the field points of a scheme would discard nilpotents.
For each local ring we instead factor the whole morphism, especially
the canonical one obtained from the stalk. This embeds each stalk
into a domain.
-/

namespace Schubert
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u

/-- Every map from a local test ring factors through an integral affine scheme. -/
def HasDomainFactors (X : Scheme.{u}) : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] (f : Spec (CommRingCat.of R) ⟶ X),
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (φ : A →+* R)
      (g : Spec (CommRingCat.of A) ⟶ X), Spec.map (CommRingCat.ofHom φ) ≫ g = f

private theorem domain_at_point {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y]
    (f : Spec R ⟶ X) (i : Spec R ⟶ Y) (g : Y ⟶ X) (e : i ≫ g = f)
    (h : Function.Injective (Scheme.stalkClosedPointTo f).hom) :
    IsDomain (X.presheaf.stalk (f (closedPoint R))) := by
  subst f
  rw [Scheme.stalkClosedPointTo_comp] at h
  apply Function.Injective.isDomain (g.stalkMap (i (closedPoint R))).hom
  intro x y hxy
  exact h (congrArg (Scheme.stalkClosedPointTo i).hom hxy)

/-- The canonical map from the spectrum of a stalk detects the domain property. -/
theorem HasDomainFactors.domain {X : Scheme.{u}} (fac : HasDomainFactors X) (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  obtain ⟨A,_,_,φ,g,e⟩ := @fac (X.presheaf.stalk x) _ (X.toLocallyRingedSpace.isLocalRing x)
    (X.fromSpecStalk x)
  have h : Function.Injective (Scheme.stalkClosedPointTo (X.fromSpecStalk x)).hom := by
    rw [Scheme.stalkClosedPointTo_fromSpecStalk]
    exact (ConcreteCategory.bijective_of_isIso _).injective
  have d := domain_at_point (X.fromSpecStalk x) (Spec.map (CommRingCat.ofHom φ)) g e h
  rwa [Scheme.fromSpecStalk_closedPoint] at d

/-- Local factorizations into domains exclude infinitesimal structure. -/
theorem HasDomainFactors.reduced {X : Scheme.{u}} (fac : HasDomainFactors X) :
    AlgebraicGeometry.IsReduced X := by
  let := fac.domain
  exact isReduced_of_isReduced_stalk X

end Schubert
