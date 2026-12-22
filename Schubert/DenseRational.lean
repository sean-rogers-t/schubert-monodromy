module

public import Schubert.DenseBirational
public import Schubert.ReducedField

@[expose] public section

/-!
# Pure transcendence of the function field gives rationality over k

The dimension is explicit. We use Mathlib's affine space, not just its
spectrum model, and an actual isomorphism between dense open subschemes.
-/

noncomputable section
namespace Schubert.RedClosure
open CategoryTheory AlgebraicGeometry

universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (sX : X ⟶ Spec ↧k) (sY : Y ⟶ Spec ↧k)

theorem birational_of_algEquiv [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    (e : letI := functionAlgebra sX
         letI := functionAlgebra sY
         Y.functionField ≃ₐ[k] X.functionField) :
    Scheme.BirationalOver sX sY := by
  let := functionAlgebra sX
  let := functionAlgebra sY
  let i : Spec X.functionField ≅ Spec Y.functionField :=
    Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  apply birational sX sY i
  change Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ _ = _
  rw [← Spec.map_preimage (Y.fromSpecStalk _ ≫ sY),← Spec.map_comp,
    ← Spec.map_preimage (X.fromSpecStalk _ ≫ sX),Spec.map_inj]
  exact CommRingCat.hom_ext (RingHom.ext fun c => e.commutes c)

def affineStructure (k I : Type u) [Field k] : Spec ↧(MvPolynomial I k) ⟶ Spec ↧k :=
  Spec.map (CommRingCat.ofHom MvPolynomial.C)

def affineFunction (k I : Type u) [Field k] :
    letI := functionAlgebra (affineStructure k I)
    FractionRing (MvPolynomial I k) ≃ₐ[k] (Spec ↧(MvPolynomial I k)).functionField := by
  let R : CommRingCat := ↧(MvPolynomial I k)
  let : Algebra k R := inferInstanceAs (Algebra k (MvPolynomial I k))
  let : IsDomain R := inferInstanceAs (IsDomain (MvPolynomial I k))
  letI : Algebra k (Spec R).functionField := functionAlgebra (affineStructure k I)
  letI : Algebra R (Spec R).functionField :=
    (StructureSheaf.toStalk R (genericPoint (Spec R))).hom.toAlgebra
  let : IsFractionRing R (Spec R).functionField := functionField_isFractionRing_of_affine R
  have eq : algebraMap k (Spec R).functionField =
      (algebraMap R (Spec R).functionField).comp (algebraMap k R) := by
    change (Spec.preimage ((Spec R).fromSpecStalk _ ≫ affineStructure k I)).hom = _
    rw [Spec.fromSpecStalk_eq', affineStructure]
    erw [← Spec.map_comp, Spec.preimage_map]
    rfl
  let : IsScalarTower k R (Spec R).functionField := .of_algebraMap_eq' eq
  exact (FractionRing.algEquiv R (Spec R).functionField).restrictScalars k

theorem rational [LocallyOfFiniteType sX] (I : Type u) [Finite I]
    (e : letI := functionAlgebra sX
         FractionRing (MvPolynomial I k) ≃ₐ[k] X.functionField) :
    Scheme.BirationalOver sX (𝔸(I; Spec ↧k) ↘ Spec ↧k) := by
  let := functionAlgebra sX
  let := functionAlgebra (affineStructure k I)
  have h := (AffineSpace.SpecIso I ↧k).inv.birationalOver _ _
    (AffineSpace.SpecIso_inv_over ↧k)
  let : LocallyOfFiniteType (affineStructure k I) := by
    rw [show affineStructure k I = _ from (AffineSpace.SpecIso_inv_over (n:=I) ↧k).symm]
    infer_instance
  exact (birational_of_algEquiv sX (affineStructure k I)
    ((affineFunction k I).symm.trans e)).trans h

end Schubert.RedClosure
