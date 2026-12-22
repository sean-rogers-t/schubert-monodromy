module

public import Schubert.DenseIso
public import Schubert.ReducedClosure
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

@[expose] public section

/-!
# Restriction to the reduced closures

If a proper map identifies the residue fields at x and f(x), its
restriction to the integral closed subschemes they generate is an
isomorphism over a dense open in the latter.
-/

noncomputable section
namespace Schubert.RedClosure
open CategoryTheory AlgebraicGeometry

universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)

theorem map_ker : (incl (f x)).ker ≤ (incl x ≫ f).ker := by
  rw [Scheme.Hom.ker_comp, incl, incl, Scheme.Hom.imageι, Scheme.Hom.imageι,
    Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.map_ker, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  exact Scheme.Hom.le_ker_comp _ _

def map : scheme x ⟶ scheme (f x) :=
  IsClosedImmersion.lift (incl (f x)) (incl x ≫ f) (map_ker f x)

@[reassoc]
theorem map_incl : map f x ≫ incl (f x) = incl x ≫ f :=
  IsClosedImmersion.lift_fac _ _ _

instance proper [IsProper f] : IsProper (map f x) := by
  have : IsProper (map f x ≫ incl (f x)) := by
    rw [map_incl]
    infer_instance
  exact IsProper.of_comp _ (incl (f x))

theorem point_factor :
    ∃ φ : Y.residueField (f x) ⟶ (scheme (f x)).functionField,
      Spec.map φ ≫ Y.fromSpecResidueField (f x) =
        (scheme (f x)).fromSpecStalk (genericPoint (scheme (f x))) ≫ incl (f x) := by
  let Z := scheme (f x)
  let t := Z.fromSpecStalk (genericPoint Z) ≫ incl (f x)
  obtain ⟨⟨b,φ⟩,hφ⟩ := (Scheme.SpecToEquivOfField Z.functionField Y).symm.surjective t
  change Spec.map φ ≫ Y.fromSpecResidueField b = t at hφ
  have e : b = f x := by
    let c : Spec ↧Z.functionField := IsLocalRing.closedPoint (Z.presheaf.stalk (genericPoint Z))
    have h := congrArg (fun g => g c) hφ
    refine (Scheme.fromSpecResidueField_apply b (Spec.map φ c)).symm.trans (h.trans ?_)
    have h0 : Z.fromSpecStalk (genericPoint Z) c = genericPoint Z :=
      Scheme.fromSpecStalk_closedPoint
    exact (congrArg (incl (f x)) h0).trans (generic _)
  subst b
  exact ⟨φ,hφ⟩

theorem section_of_bijective (e : Function.Bijective (f.residueFieldMap x).hom) :
    ∃ v : Spec (scheme (f x)).functionField ⟶ scheme x, IsDominant v ∧
      v ≫ map f x = (scheme (f x)).fromSpecStalk (genericPoint (scheme (f x))) := by
  obtain ⟨φ,hφ⟩ := point_factor f x
  let h : Y.residueField (f x) ≅ X.residueField x :=
    (RingEquiv.ofBijective (f.residueFieldMap x).hom e).toCommRingCatIso
  let j := h.inv ≫ φ
  let v := Spec.map j ≫ (X.fromSpecResidueField x).toImage
  have hj : f.residueFieldMap x ≫ j = φ := h.hom_inv_id_assoc _
  have : IsDominant (Spec.map j) := by
    rw [isDominant_iff]
    apply Function.Surjective.denseRange
    exact fun z => ⟨IsLocalRing.closedPoint _,Subsingleton.elim _ z⟩
  refine ⟨v,inferInstance,?_⟩
  rw [← cancel_mono (incl (f x)), Category.assoc,map_incl,← hφ]
  change (Spec.map j ≫ (X.fromSpecResidueField x).toImage) ≫
    (X.fromSpecResidueField x).imageι ≫ f = _
  rw [Category.assoc,Scheme.Hom.toImage_imageι_assoc,
    ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,← Category.assoc,
    ← Spec.map_comp,hj]

theorem iso_open [IsProper f] (e : Function.Bijective (f.residueFieldMap x).hom) :
    ∃ U : (scheme (f x)).Opens, genericPoint (scheme (f x)) ∈ U ∧
      Dense (U : Set (scheme (f x))) ∧ IsIso (map f x ∣_ U) := by
  obtain ⟨v,_,h⟩ := section_of_bijective f x e
  exact generic_iso (map f x) v h

end Schubert.RedClosure
