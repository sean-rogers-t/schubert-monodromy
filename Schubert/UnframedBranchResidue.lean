module

public import Schubert.UnframedBranchRational
public import Schubert.RelativeProblem

@[expose] public section

/-!
# Residue fields and descent over an intermediate field

For any field-valued point of a scheme over k, its residue field inside
the value field is its least field of definition. The algebra structure
on the residue field is induced by the given structural morphism.
-/

noncomputable section
namespace Schubert.BranchChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X : Scheme.{u}} (p : X ⟶ Spec ↧k)

@[instance_reducible] def coeffAlgebra (b : X) : Algebra k (X.residueField b) :=
  (Spec.preimage (X.fromSpecResidueField b ≫ p)).hom.toAlgebra

variable (x : Spec ↧K ⟶ X)
  (h : x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k K)))

def pointHom (h : x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    letI := coeffAlgebra p (x (IsLocalRing.closedPoint K))
    X.residueField (x (IsLocalRing.closedPoint K)) →ₐ[k] K := by
  letI := coeffAlgebra p (x (IsLocalRing.closedPoint K))
  let r := Scheme.descResidueField (Scheme.stalkClosedPointTo x)
  refine { toRingHom := r.hom, commutes' := ?_ }
  intro t
  have eq : Spec.preimage (X.fromSpecResidueField (x (IsLocalRing.closedPoint K)) ≫ p) ≫ r =
      CommRingCat.ofHom (algebraMap k K) := by
    rw [← Spec.map_inj,Spec.map_comp,Spec.map_preimage,← Category.assoc]
    exact (congrArg (fun f => f ≫ p)
      (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X x)).trans h
  exact congrArg (fun f => f.hom t) eq

/-- The field-valued point above an intermediate field need not have the
same codomain field as the canonical residue-field point. -/
def OverField (L : IntermediateField k K) : Prop :=
  ∃ y : Spec ↧L ⟶ X,
    y ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k L)) ∧
    Spec.map (CommRingCat.ofHom (algebraMap L K)) ≫ y = x

theorem overField_iff (h : x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (L : IntermediateField k K) :
    letI := coeffAlgebra p (x (IsLocalRing.closedPoint K))
    OverField p x L ↔ (pointHom p x h).fieldRange ≤ L := by
  let b := x (IsLocalRing.closedPoint K)
  let := coeffAlgebra p b
  let j := X.fromSpecResidueField b
  let r : X.residueField b ⟶ ↧K := Scheme.descResidueField (Scheme.stalkClosedPointTo x)
  let i := CommRingCat.ofHom (algebraMap L K)
  have factor : Spec.map r ≫ j = x :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X x
  constructor
  · rintro ⟨y,_,hy⟩
    obtain ⟨⟨c,s⟩,hs⟩ := (Scheme.SpecToEquivOfField L X).symm.surjective y
    change Spec.map s ≫ X.fromSpecResidueField c = y at hs
    have eq : (⟨b,r⟩ : Σ a, X.residueField a ⟶ ↧K) = ⟨c,s ≫ i⟩ := by
      apply (Scheme.SpecToEquivOfField K X).symm.injective
      change Spec.map r ≫ j = Spec.map (s ≫ i) ≫ X.fromSpecResidueField c
      rw [Spec.map_comp,Category.assoc,hs,hy,factor]
    obtain ⟨e,he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp eq
    change r = (X.residueFieldCongr e).hom ≫ s ≫ i at he
    rintro _ ⟨v,rfl⟩
    change r.hom v ∈ L
    rw [he]
    exact (s.hom ((X.residueFieldCongr e).hom.hom v)).property
  · intro le
    let f : X.residueField b →ₐ[k] K := pointHom p x h
    let g : X.residueField b →ₐ[k] L := f.codRestrict L.toSubalgebra (fun t => le ⟨t,rfl⟩)
    let s : X.residueField b ⟶ ↧L := CommRingCat.ofHom g.toRingHom
    refine ⟨Spec.map s ≫ j,?_,?_⟩
    · rw [Category.assoc,← Spec.map_preimage (j ≫ p),← Spec.map_comp,Spec.map_inj]
      exact CommRingCat.hom_ext (RingHom.ext fun t => g.commutes t)
    · change Spec.map i ≫ Spec.map s ≫ j = x
      rw [← Category.assoc,← Spec.map_comp]
      exact factor

open Relative Global

variable {α β ι : Type u} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem input_inj : Function.Injective (input k (a:=a) (α:=α) (β:=β) (R:=K)) := by
  intro B C e
  apply ((problem α β a).target ↧K).symm.injective
  rw [← input_down k,← input_down k,e]

theorem input_field_iff (B : Inputs K α β (Model.inputRanks α β a))
    (L : IntermediateField k K) :
    OverField prod.fst (input k (a:=a) B) L ↔ DefinedOver B L := by
  constructor
  · rintro ⟨y,hy,eq⟩
    let C := (problem α β a).target ↧L (y ≫ down k α β a)
    have yc : input k (a:=a) C = y := by
      apply prod.hom_ext
      · rw [input,prod.lift_fst,hy]
      · change _ ≫ down k α β a = _
        rw [input_down]
        exact Equiv.symm_apply_apply _ _
    refine ⟨C,input_inj (a:=a) (k:=k) ?_⟩
    rw [← yc] at eq
    exact (input_natural k (a:=a) L.val C).symm.trans eq
  · rintro ⟨C,rfl⟩
    exact ⟨input k (a:=a) C,prod.lift_fst _ _,input_natural k (a:=a) L.val C⟩

theorem input_residue_field (B : Inputs K α β (Model.inputRanks α β a)) :
    let x := input k (a:=a) B
    let b := x (IsLocalRing.closedPoint K)
    letI := coeffAlgebra prod.fst b
    (pointHom prod.fst x (prod.lift_fst _ _)).fieldRange = inputField k B := by
  let x := input k (a:=a) B
  have hx : x ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap k K)) := prod.lift_fst _ _
  let b := x (IsLocalRing.closedPoint K)
  let := coeffAlgebra prod.fst b
  let L := (pointHom prod.fst x hx).fieldRange
  have iff (M : IntermediateField k K) : DefinedOver B M ↔ L ≤ M :=
    (input_field_iff (a:=a) B M).symm.trans (overField_iff prod.fst x hx M)
  exact le_antisymm (le_sInf (fun M hM => (iff M).mp hM)) (sInf_le ((iff L).mpr le_rfl))

theorem input_residue_equiv (B : Inputs K α β (Model.inputRanks α β a)) :
    let b := input k (a:=a) B (IsLocalRing.closedPoint K)
    letI := coeffAlgebra prod.fst b
    Nonempty ((Base k α β a).residueField b ≃ₐ[k] inputField k B) := by
  let x := input k (a:=a) B
  let b := x (IsLocalRing.closedPoint K)
  let := coeffAlgebra prod.fst b
  have hx : x ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap k K)) := prod.lift_fst _ _
  let f := pointHom prod.fst x hx
  have eq : f.fieldRange = inputField k B := input_residue_field (a:=a) B
  rw [← eq]
  exact ⟨AlgEquiv.ofInjectiveField f⟩

end Schubert.BranchChart
