module

public import Schubert.NormalRetract
public import Schubert.ReducedCriterion

@[expose] public section

/-! # Normal local rings detected by local affine tests -/

namespace Schubert.Smoothing
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u

private theorem normal_affine {A : CommRingCat.{u}} [IsDomain A] [IsIntegrallyClosed A]
    (x : PrimeSpectrum A) : IsIntegrallyClosed ((Spec A).presheaf.stalk x) := by
  let : Algebra A ((Spec A).presheaf.stalk x) := StructureSheaf.stalkAlgebra (↑A) x
  have : IsLocalization.AtPrime (↑((Spec A).presheaf.stalk x)) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk A x
  exact isIntegrallyClosed_of_isLocalization _ x.asIdeal.primeCompl
    x.asIdeal.primeCompl_le_nonZeroDivisors

private theorem normal_at_factor {X : Scheme.{u}} {R A : CommRingCat.{u}} [IsLocalRing R]
    [IsDomain A] [IsIntegrallyClosed A]
    (q : Spec R ⟶ X) (i : Spec R ⟶ Spec A) (g : Spec A ⟶ X) (e : i ≫ g = q)
    (iso : IsIso (Scheme.stalkClosedPointTo q)) :
    IsIntegrallyClosed (X.presheaf.stalk (q (closedPoint R))) := by
  subst q
  rw [Scheme.stalkClosedPointTo_comp] at iso
  let j := g.stalkMap (i (closedPoint R))
  let r := Scheme.stalkClosedPointTo i
  have : IsIso (j ≫ r) := iso
  have hc := normal_affine (i (closedPoint R))
  have eq : j ≫ r ≫ inv (j ≫ r) = 𝟙 _ := by rw [← Category.assoc,IsIso.hom_inv_id]
  exact normal_retract j.hom (r ≫ inv (j ≫ r)).hom
    (fun a => congrArg (fun u => u.hom a) eq)

/-- Factor the canonical local test through any normal domain. -/
theorem normal_stalk_of_factors {X : Scheme.{u}}
    (fac : ∀ (R : Type u) [CommRing R] [IsLocalRing R] (q : Spec ↧R ⟶ X),
      ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : IsIntegrallyClosed A)
        (φ : A →+* R) (g : Spec ↧A ⟶ X), Spec.map (CommRingCat.ofHom φ) ≫ g = q)
    (x : X) : IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨A,_,_,_,φ,g,e⟩ := @fac (X.presheaf.stalk x) _
    (X.toLocallyRingedSpace.isLocalRing x) (X.fromSpecStalk x)
  have iso : IsIso (Scheme.stalkClosedPointTo (X.fromSpecStalk x)) := by
    rw [Scheme.stalkClosedPointTo_fromSpecStalk]
    infer_instance
  have h := normal_at_factor (X.fromSpecStalk x) (Spec.map (CommRingCat.ofHom φ)) g e iso
  rwa [Scheme.fromSpecStalk_closedPoint] at h

end Schubert.Smoothing
