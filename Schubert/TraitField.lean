module

public import Schubert.TraitChart

@[expose] public section

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}


theorem fraction [IsIntegral Y] (b η : Y) (hg : IsGenericPoint η Set.univ) :
    ∃ (_ : Algebra (Y.presheaf.stalk b) (Y.residueField η)),
    IsFractionRing (Y.presheaf.stalk b) (Y.residueField η) ∧
      Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk b) (Y.residueField η))) ≫
        Y.fromSpecStalk b = Y.fromSpecResidueField η := by
  obtain rfl : genericPoint Y = η := (genericPoint_spec Y).eq hg
  let r : Y.functionField →+* Y.residueField (genericPoint Y) :=
    (Y.residue (genericPoint Y)).hom
  let : Algebra (Y.presheaf.stalk b) (Y.residueField (genericPoint Y)) :=
    (r.comp (algebraMap (Y.presheaf.stalk b) Y.functionField)).toAlgebra
  let u : Y.functionField →ₐ[Y.presheaf.stalk b] Y.residueField (genericPoint Y) :=
    { r with commutes' := fun _ => rfl }
  refine ⟨inferInstance,IsFractionRing.of_algEquiv
    (AlgEquiv.ofBijective u ⟨u.injective,IsLocalRing.residue_surjective⟩),?_⟩
  change Spec.map (Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes (show b ∈ Set.univ from trivial)) ≫
    Y.residue _) ≫ Y.fromSpecStalk b = _
  rw [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  rfl

end Schubert.Trait
