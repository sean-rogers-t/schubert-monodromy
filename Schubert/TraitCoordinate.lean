module

public import Schubert.TraitNormal

@[expose] public section

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}

namespace Chart
variable {S : Type u} [CommRing S] [Algebra (Ring b) S] (C : Chart f b S)


/-- The chart map on the local ring factors through the entire stalk of the source. -/
theorem factor (t : Spec ↧S) :
    CommRingCat.ofHom (algebraMap (Ring b) S) ≫
      Spec.preimage ((Spec ↧S).fromSpecStalk t) =
    Y.presheaf.stalkSpecializes (C.over t) ≫ f.stalkMap (C.j t) ≫ C.j.stalkMap t := by
  apply Spec.map_injective
  apply (cancel_mono (Y.fromSpecStalk b)).mp
  rw [Spec.map_comp,Spec.map_preimage, Category.assoc,← C.pb.w,
    Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,Spec.map_comp,
    Category.assoc,Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.SpecMap_stalkMap_fromSpecStalk_assoc]

def baseMap (f : X ⟶ Y) (x : X) (h : f x ⤳ b) : Ring b →+* Ring x :=
  (Y.presheaf.stalkSpecializes h ≫ f.stalkMap x).hom

theorem local_data (t : PrimeSpectrum S) :
    ∃ (_ : Algebra S (Ring (C.j t))), IsLocalization.AtPrime (Ring (C.j t)) t.asIdeal ∧
      (algebraMap S (Ring (C.j t))).comp (algebraMap (Ring b) S) = baseMap f _ (C.over t) := by
  let := C.stalk_iso t
  let e := (asIso (C.j.stalkMap t)).commRingCatIsoToRingEquiv.symm
  let : Algebra S ((Spec ↧S).presheaf.stalk t) := StructureSheaf.stalkAlgebra S t
  have : IsLocalization.AtPrime (↑((Spec ↧S).presheaf.stalk t)) t.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk S t
  let : Algebra S (Ring (C.j t)) := (e.toRingHom.comp (StructureSheaf.toStalk S t).hom).toAlgebra
  let E : ((Spec ↧S).presheaf.stalk t) ≃ₐ[S] (Ring (C.j t)) :=
    { e with
      map_smul' := fun a x => by
        change e (a • x) = a • e x
        rw [Algebra.smul_def,Algebra.smul_def,map_mul]
        rfl }
  refine ⟨inferInstance,IsLocalization.isLocalization_of_algEquiv _ E,?_⟩
  ext a
  apply e.symm.injective
  change e.symm (e ((StructureSheaf.toStalk S t).hom (algebraMap (Ring b) S a))) = _
  refine (e.symm_apply_apply _).trans ?_
  have eq : Spec.preimage ((Spec ↧S).fromSpecStalk t) = StructureSheaf.toStalk S t := by
    apply Spec.map_injective
    exact (Spec.map_preimage _).trans (Spec.fromSpecStalk_eq' ↧S _)
  have hh := C.factor t
  exact congrArg (fun m => m.hom a)
    ((congrArg (fun u => CommRingCat.ofHom (algebraMap (Ring b) S) ≫ u) eq.symm).trans hh)

end Chart

end Schubert.Trait
