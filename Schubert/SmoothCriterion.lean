module

public import Schubert.SmoothRetract

@[expose] public section

/-! # Local test factorization gives smoothness of a scheme morphism -/

namespace Schubert.Smoothing
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u

variable {X : Scheme.{u}} {k : Type u} [CommRing k]

private theorem stalk_from_factor (f : X ⟶ Spec ↧k)
    {R A : CommRingCat.{u}} (q : Spec R ⟶ X) (x : Spec R)
    (iso : IsIso (q.stalkMap x)) (i : Spec R ⟶ Spec A) (g : Spec A ⟶ X)
    (φ : CommRingCat.of k ⟶ A) (h : φ.hom.FormallySmooth)
    (e : i ≫ g = q) (eq : g ≫ f = Spec.map φ) :
    (f.stalkMap (q x)).hom.FormallySmooth := by
  subst q
  rw [Scheme.Hom.stalkMap_comp] at iso
  refine @retract _ _ _ _ (f.stalkMap (g (i x))) (g.stalkMap (i x)) (i.stalkMap x) iso ?_
  have hh : ((g ≫ f).stalkMap (i x)).hom.FormallySmooth := by
    rw [eq]
    exact affine_stalk _ h _
  rw [Scheme.Hom.stalkMap_comp] at hh
  exact hh

/-- The intermediate formally smooth algebras need not themselves
be of finite presentation. In applications they are localizations of
polynomial rings at primes, possibly at non-closed points. -/
theorem smooth_of_factors (f : X ⟶ Spec ↧k) [LocallyOfFinitePresentation f]
    (fac : ∀ (R : Type u) [CommRing R] [IsLocalRing R] (q : Spec ↧R ⟶ X),
      ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.FormallySmooth k A)
        (φ : A →+* R) (g : Spec ↧A ⟶ X),
        Spec.map (CommRingCat.ofHom φ) ≫ g = q ∧
        g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k A))) : Smooth f := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,← top_le_iff]
  intro x _
  rw [Scheme.Hom.mem_smoothLocus]
  obtain ⟨A,_,_,_,φ,g,e,eq⟩ := @fac (X.presheaf.stalk x) _
    (X.toLocallyRingedSpace.isLocalRing x) (X.fromSpecStalk x)
  have iso : IsIso ((X.fromSpecStalk x).stalkMap (closedPoint (X.presheaf.stalk x))) := by
    have : IsIso (Scheme.stalkClosedPointTo (X.fromSpecStalk x)) := by
      rw [Scheme.stalkClosedPointTo_fromSpecStalk]
      infer_instance
    unfold Scheme.stalkClosedPointTo at this
    exact IsIso.of_isIso_comp_right _ (stalkClosedPointIso (X.presheaf.stalk x)).hom
  have hh : (algebraMap k A).FormallySmooth := RingHom.formallySmooth_algebraMap.mpr inferInstance
  have hx := stalk_from_factor f (X.fromSpecStalk x) _ iso
    (Spec.map (CommRingCat.ofHom φ)) g (CommRingCat.ofHom (algebraMap k A)) hh e eq
  rwa [Scheme.fromSpecStalk_closedPoint] at hx

end Schubert.Smoothing
