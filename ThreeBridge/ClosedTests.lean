module

public import ThreeBridge.Closed
public import ThreeBridge.TraitLifts
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Algebra points of the closed incidence over an affine base

An isomorphism from Spec S to the whole closed incidence over Spec R gives
both the ordinary and base-changed points. The equations are tested over
each coefficient ring, including rings with nilpotents.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Closed

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schubert.Descent
open scoped TensorProduct

variable {R S E D L A B : Type} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing E] [CommRing D] [Algebra R E] [Algebra R D]
    [CommRing L] [Algebra R L] [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
    {n m : ℕ} {J : Rule R n} {h : Compatible J}

/-- An affine presentation of the entire closed scheme over the base. -/
structure Model (h : Compatible J) (m : ℕ) (S : Type) [CommRing S] [Algebra R S] where
  iso : Spec ↧S ≅ X h m
  over : iso.hom ≫ projection h m = Spec.map (CommRingCat.ofHom (algebraMap R S))

namespace Model

variable (C : Model h m S)

theorem pb :
    IsPullback C.iso.hom (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (projection h m) (𝟙 _) :=
  IsPullback.of_horiz_isIso ⟨C.over.trans (Category.comp_id _).symm⟩

def lifts (E : Type) [CommRing E] [Algebra R E] :
    (S →ₐ[R] E) ≃ Lifts h m (algebraMap R E) :=
  Trait.liftsOfPullback C.pb (Category.comp_id _)

theorem lifts_apply (φ : S →ₐ[R] E) :
    (C.lifts E φ).val = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ C.iso.hom := rfl

theorem lifts_natural (g : E →ₐ[R] D) (φ : S →ₐ[R] E) :
    (C.lifts D (g.comp φ)).val =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (C.lifts E φ).val := by
  change Spec.map (CommRingCat.ofHom (g.toRingHom.comp φ.toRingHom)) ≫ C.iso.hom = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, lifts_apply]

/-- The generic point case uses E an algebraic closure of the fraction field. -/
def points (E : Type) [CommRing E] [Algebra R E] :
    (S →ₐ[R] E) ≃ {P : Plane E (Fin n) (Fin 0) m // J E (algebraMap R E) (rawPlane P) = ⊥} :=
  (C.lifts E).trans (Closed.points h m (algebraMap R E))

theorem points_apply (φ : S →ₐ[R] E) :
    (C.points E φ).val = plane h m (C.lifts E φ).val := rfl

theorem points_natural (g : E →ₐ[R] D) (φ : S →ₐ[R] E) :
    (C.points D (g.comp φ)).val = mapPlane g.toRingHom (C.points E φ).val := by
  rw [points_apply, points_apply, lifts_natural, plane_map]

theorem points_raw_natural (g : E →ₐ[R] D) (φ : S →ₐ[R] E) :
    rawPlane (C.points D (g.comp φ)).val =
      Submodule.span D ((fun v : Fin n → E ↦ g ∘ v) ''
        (rawPlane (C.points E φ).val : Set (Fin n → E))) := by
  rw [points_natural, rawPlane_map]
  rfl

/-- All A-points over a fixed L-point of the base, with no need to choose
a separate R-algebra structure on the coefficient ring A. -/
def fiberPoints (L : Type) [CommRing L] [Algebra R L]
    (A : Type) [CommRing A] [Algebra L A] :
    (L ⊗[R] S →ₐ[L] A) ≃ {P : Plane A (Fin n) (Fin 0) m //
      J A ((algebraMap L A).comp (algebraMap R L)) (rawPlane P) = ⊥} := by
  letI : Algebra R A := ((algebraMap L A).comp (algebraMap R L)).toAlgebra
  haveI : IsScalarTower R L A := IsScalarTower.of_algebraMap_eq' rfl
  exact (AlgHom.liftEquiv R L S A).symm.trans (C.points A)

theorem fiberPoints_natural (g : A →ₐ[L] B) (φ : L ⊗[R] S →ₐ[L] A) :
    (C.fiberPoints L B (g.comp φ)).val = mapPlane g.toRingHom (C.fiberPoints L A φ).val := by
  let : Algebra R A := ((algebraMap L A).comp (algebraMap R L)).toAlgebra
  let : Algebra R B := ((algebraMap L B).comp (algebraMap R L)).toAlgebra
  have : IsScalarTower R L A := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R L B := IsScalarTower.of_algebraMap_eq' rfl
  exact C.points_natural (g.restrictScalars R) ((AlgHom.liftEquiv R L S A).symm φ)

theorem fiberPoints_raw_natural (g : A →ₐ[L] B) (φ : L ⊗[R] S →ₐ[L] A) :
    rawPlane (C.fiberPoints L B (g.comp φ)).val =
      Submodule.span B ((fun v : Fin n → A ↦ g ∘ v) ''
        (rawPlane (C.fiberPoints L A φ).val : Set (Fin n → A))) := by
  rw [fiberPoints_natural, rawPlane_map]
  rfl

end Model
end ThreePlane.Closed
