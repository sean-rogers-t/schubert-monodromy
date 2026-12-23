module

public import ThreeBridge.TraitLifts
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Representing the entire fibre over a point of the trait

For a map from Spec L to the trait, the algebra L ⊗[R] S represents the
fibre on every L-algebra. This supplies the universal test and commutes
with changes of coefficients, including maps to nonreduced algebras.
No R-algebra structure is required as extra data on the test algebra.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Trait

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}
  {S L A B : Type u} [CommRing S] [CommRing L] [CommRing A] [CommRing B]
  [Algebra (Ring b) S] [Algebra (Ring b) L] [Algebra L A] [Algebra L B]

/-- The point of the base obtained by composition with the stalk map. -/
abbrev point (b : Y) (L : Type u) [CommRing L] [Algebra (Ring b) L] : Spec ↧L ⟶ Y :=
  Spec.map (CommRingCat.ofHom (algebraMap (Ring b) L)) ≫ Y.fromSpecStalk b

/-- All lifts to the source over a specified point of the base. -/
abbrev FiberLift (f : X ⟶ Y) (y : Spec ↧L ⟶ Y) (A : Type u) [CommRing A] [Algebra L A] :=
  {w : Spec ↧A ⟶ X //
    w ≫ f = Spec.map (CommRingCat.ofHom (algebraMap L A)) ≫ y}

/-- Change the test algebra while keeping the point of the base fixed. -/
def FiberLift.map {y : Spec ↧L ⟶ Y} (g : A →ₐ[L] B) (x : FiberLift f y A) :
    FiberLift f y B :=
  ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ x.val, by
    rw [Category.assoc, x.property, ← Category.assoc, spec_over]⟩

namespace Chart

variable (C : Chart f b S)

/-- The full algebra of the fibre represents all lifts. -/
def fiberLifts (L : Type u) [CommRing L] [Algebra (Ring b) L]
    (A : Type u) [CommRing A] [Algebra L A] :
    (L ⊗[Ring b] S →ₐ[L] A) ≃ FiberLift f (point b L) A := by
  letI : Algebra (Ring b) A := ((algebraMap L A).comp (algebraMap (Ring b) L)).toAlgebra
  haveI : IsScalarTower (Ring b) L A := IsScalarTower.of_algebraMap_eq' rfl
  refine (AlgHom.liftEquiv (Ring b) L S A).symm.trans (liftsOfPullback C.pb ?_)
  change Spec.map (CommRingCat.ofHom ((algebraMap L A).comp (algebraMap (Ring b) L))) ≫
    Y.fromSpecStalk b = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- Restriction to the right tensor factor, as an ordinary ring map. -/
abbrev rightRestriction (φ : L ⊗[Ring b] S →ₐ[L] A) : S →+* A :=
  φ.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := Ring b) (A := L) (B := S)).toRingHom

theorem fiberLifts_apply (φ : L ⊗[Ring b] S →ₐ[L] A) :
    (C.fiberLifts L A φ).val =
      Spec.map (CommRingCat.ofHom (rightRestriction φ)) ≫ C.j := rfl

theorem fiberLifts_natural (g : A →ₐ[L] B) (φ : L ⊗[Ring b] S →ₐ[L] A) :
    (C.fiberLifts L B (g.comp φ)).val =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (C.fiberLifts L A φ).val := by
  change Spec.map (CommRingCat.ofHom (g.toRingHom.comp (rightRestriction φ))) ≫ C.j = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, fiberLifts_apply]

theorem fiberLifts_comp (g : A →ₐ[L] B) (φ : L ⊗[Ring b] S →ₐ[L] A) :
    C.fiberLifts L B (g.comp φ) = FiberLift.map g (C.fiberLifts L A φ) :=
  Subtype.ext (C.fiberLifts_natural g φ)

/-- The universal lift on the entire fibre algebra. -/
def universal (L : Type u) [CommRing L] [Algebra (Ring b) L] :
    FiberLift f (point b L) (L ⊗[Ring b] S) :=
  C.fiberLifts L _ (AlgHom.id L _)

theorem universal_map (φ : L ⊗[Ring b] S →ₐ[L] A) :
    FiberLift.map φ (C.universal L) = C.fiberLifts L A φ :=
  (C.fiberLifts_comp φ (AlgHom.id L _)).symm

theorem universal_injective (L : Type u) [CommRing L] [Algebra (Ring b) L]
    (A : Type u) [CommRing A] [Algebra L A] :
    Function.Injective (fun φ : L ⊗[Ring b] S →ₐ[L] A => FiberLift.map φ (C.universal L)) := by
  simpa only [universal_map] using (C.fiberLifts L A).injective

end Chart
end ThreePlane.Trait
