module

public import Schubert.TraitEtale
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.RingTheory.Length

@[expose] public section

/-! # Geometric points and stalks of an étale scheme over an algebraically closed field -/

noncomputable section
namespace Schubert.Cycles
open CategoryTheory AlgebraicGeometry IsLocalRing

universe u
variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec ↧k) [Etale f]

omit [Etale f] in
theorem finite_source [IsFinite f] : Finite X := by
  have h := f.finite_preimage_singleton (closedPoint k)
  exact Set.finite_univ_iff.mp (h.subset (fun _ _ => Subsingleton.elim _ _))

include f in
theorem stalk_field (x : X) : IsField (X.presheaf.stalk x) := by
  apply isField_iff_maximalIdeal_eq.mpr
  rw [← Trait.etale_map f x]
  have h (y : Spec ↧k) : maximalIdeal ((Spec ↧k).presheaf.stalk y) = ⊥ := by
    let z : Spec ↧k := closedPoint k
    rw [Subsingleton.elim y z]
    let e := (stalkClosedPointIso ↧k).commRingCatIsoToRingEquiv.symm
    rw [← map_maximalIdeal_of_surjective (R:=k)
      (S:=(Spec ↧k).presheaf.stalk z) e.toRingHom e.surjective,
      maximalIdeal_eq_bot,Ideal.map_bot]
  rw [Double.fiberIdealAt,h,Ideal.map_bot]

include f in
theorem stalk_length (x : X) :
    Module.length (X.presheaf.stalk x) (X.presheaf.stalk x) = 1 := by
  let := (stalk_field f x).toField
  exact Module.length_eq_one _ _

variable [IsAlgClosed k]

theorem residue_degree (x : X) : f.residueDegree x = 1 := by
  let K := (Spec ↧k).residueField (f x)
  let : Algebra K (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  let : IsAlgClosed K := IsAlgClosed.of_ringEquiv k K
    (Scheme.Spec.residueFieldIsoOfField (f x)).commRingCatIsoToRingEquiv.symm
  have : Algebra.IsAlgebraic K (X.residueField x) :=
    Algebra.IsSeparable.isAlgebraic _ _
  exact Module.finrank_of_bijective_algebraMap
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=K) (K:=X.residueField x))

omit [Etale f] in
def points [IsFinite f] : {s : Spec ↧k ⟶ X // s ≫ f = 𝟙 _} ≃ X := by
  let := IsLocallyArtinian.of_locallyQuasiFinite f
  exact (pointEquivClosedPoint f).trans
    ⟨fun x => x.val,fun x => ⟨x,isClosed_discrete _⟩,fun _ => rfl,fun _ => rfl⟩

end Schubert.Cycles
