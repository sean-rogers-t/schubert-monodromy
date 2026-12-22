module

public import Schubert.ReducedClosure
public import Schubert.UnframedBranchResidue

@[expose] public section

/-!
# Function field of the reduced closure

All algebra structures are induced by the structural morphisms. A closed
immersion identifies the residue fields, and the generic stalk of the
integral closure scheme is already a field.
-/

noncomputable section
namespace Schubert.RedClosure
open CategoryTheory AlgebraicGeometry BranchChart

universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}}

theorem residue_bijective (i : X ⟶ Y) [IsPreimmersion i] (x : X) :
    Function.Bijective (i.residueFieldMap x).hom := by
  refine ⟨(i.residueFieldMap x).hom.injective,fun t => ?_⟩
  obtain ⟨r,hr⟩ := IsLocalRing.residue_surjective (R:=X.presheaf.stalk x) t
  obtain ⟨s,hs⟩ := i.stalkMap_surjective x r
  refine ⟨Y.residue _ s,?_⟩
  change (i.residueFieldMap x) (Y.residue _ s) = t
  rw [← CommRingCat.comp_apply,Scheme.residue_residueFieldMap,CommRingCat.comp_apply,hs]
  exact hr

def fieldEquiv (i : X ⟶ Y) (p : Y ⟶ Spec ↧k) (x : X)
    (h : Function.Bijective (i.residueFieldMap x).hom) :
    letI := coeffAlgebra p (i x)
    letI := coeffAlgebra (i ≫ p) x
    Y.residueField (i x) ≃ₐ[k] X.residueField x := by
  letI := coeffAlgebra p (i x)
  letI := coeffAlgebra (i ≫ p) x
  have eq : Spec.preimage (Y.fromSpecResidueField (i x) ≫ p) ≫ i.residueFieldMap x =
      Spec.preimage (X.fromSpecResidueField x ≫ i ≫ p) := by
    rw [← Spec.map_inj,Spec.map_comp,Spec.map_preimage,Spec.map_preimage,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc]
  exact AlgEquiv.ofBijective
    ({toRingHom := (i.residueFieldMap x).hom,
      commutes' := fun c => congrArg (fun f => f.hom c) eq} :
      Y.residueField (i x) →ₐ[k] X.residueField x) h

@[instance_reducible] def functionAlgebra [IsIntegral X] (p : X ⟶ Spec ↧k) :
    Algebra k X.functionField :=
  (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p)).hom.toAlgebra

def functionResidue [IsIntegral X] (p : X ⟶ Spec ↧k) :
    letI := functionAlgebra p
    letI := coeffAlgebra p (genericPoint X)
    X.functionField ≃ₐ[k] X.residueField (genericPoint X) := by
  letI := functionAlgebra p
  letI := coeffAlgebra p (genericPoint X)
  let g := genericPoint X
  have eq : Spec.preimage (X.fromSpecStalk g ≫ p) ≫ X.residue g =
      Spec.preimage (X.fromSpecResidueField g ≫ p) := by
    rw [← Spec.map_inj,Spec.map_comp,Spec.map_preimage,Spec.map_preimage,
      Scheme.fromSpecResidueField,Category.assoc]
  let f : X.functionField →ₐ[k] X.residueField g :=
    { toRingHom := (X.residue g).hom
      commutes' := fun c => congrArg (fun φ => φ.hom c) eq }
  exact AlgEquiv.ofBijective f ⟨f.injective,
    IsLocalRing.residue_surjective (R:=X.presheaf.stalk g)⟩

def fieldOfClosure (p : X ⟶ Spec ↧k) (b : X) :
    letI := coeffAlgebra p b
    letI := functionAlgebra (incl b ≫ p)
    X.residueField b ≃ₐ[k] (scheme b).functionField := by
  letI := functionAlgebra (incl b ≫ p)
  have e : letI := coeffAlgebra p (incl b (genericPoint (scheme b)))
           X.residueField (incl b (genericPoint (scheme b))) ≃ₐ[k] (scheme b).functionField := by
    letI := coeffAlgebra p (incl b (genericPoint (scheme b)))
    letI := coeffAlgebra (incl b ≫ p) (genericPoint (scheme b))
    exact (fieldEquiv (incl b) p _ (residue_bijective _ _)).trans
      (functionResidue (incl b ≫ p)).symm
  rw [generic] at e
  exact e

end Schubert.RedClosure
