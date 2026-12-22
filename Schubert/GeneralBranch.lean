module

public import Schubert.SingleField
public import Schubert.GenericBranch

@[expose] public section

/-!
# A common open with exactly one critical plane

The field need not be algebraically closed. The unique plane is defined
over the input field itself.
-/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

open FiberDescent

theorem marked_injective :
    Function.Injective (marked k (R:=K) (α:=α) (β:=β) (a:=a)) := by
  intro T D e
  have h := congrArg (fun v => v ≫ toAbsolute k α β a) e
  rw [marked_absolute,marked_absolute] at h
  exact ((problem α β a).source _).symm.injective h

theorem residue_char [CharZero k] (x : Relative.Marked k α β a) :
    CharZero ((Relative.Marked k α β a).residueField x) := by
  let := BranchChart.coeffAlgebra (toField k α β a) x
  exact charZero_of_injective_algebraMap (algebraMap k _).injective

variable [CharZero k] (hk : 0 < Fintype.card α) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk cap total in
theorem single_plane (B : Inputs K α β (Model.inputRanks α β a))
    (hb : input k (a := a) B (IsLocalRing.closedPoint K) ∈ branchSet k α β a)
    (s : Single (projection k α β a) (ramificationSet k α β a)
      (input k (a := a) B (IsLocalRing.closedPoint K))) :
    ∃! H : SolutionsGr K α β, Critical (d := fun i => Fintype.card β - a i) H B := by
  rw [← image_eq_branch] at hb
  obtain ⟨v,⟨hv,he⟩,hu⟩ := s.rational (fun x _ => residue_char k x) hb (input k (a:=a) B) rfl
  obtain ⟨T,rfl⟩ := represented_over k v (by
    rw [toField,← Category.assoc,he,input,CategoryTheory.Limits.prod.lift_fst])
  rw [marked_projection] at he
  have be := input_injective k he
  have dim := Nat.add_pos_left hk (Fintype.card β)
  refine ⟨T.2.1,(congrArg (Critical (d := fun i => Fintype.card β - a i) T.2.1) be).mp
    (critical_of_ramification k hk cap total hv),?_⟩
  intro H hH
  let A : Solutions (Fintype.card α) (underlying B) := ⟨H.toSubmodule,solution_dim _,hH.1⟩
  obtain ⟨marks⟩ := marks_nonempty A
  let D : Data K α β a := ⟨B,(fieldEquiv B dim).symm ⟨A,marks⟩⟩
  have eq : D.2.1 = H := Grassmannian.ext rfl
  have sing : Singular D := by
    unfold Singular
    rw [eq]
    exact mt (GrassField.surjective_iff _ _).mpr hH.2
  have hg : Good k D := by
    unfold Good
    rw [project_point]
    rw [image_eq_branch] at hb
    exact ((branch_iff k _).mp hb).1
  have same : D = T := marked_injective k (hu (marked k (a:=a) D)
    ⟨(ramification_point k hk cap total D).mpr ⟨hg,sing⟩,marked_projection k D⟩)
  exact eq.symm.trans (congrArg (fun W : Data K α β a => W.2.1) same)

include hk cap total in
theorem general_branch_planes (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (h : (branchSet k α β a).Nonempty) :
    ∃ (V : (Base k α β a).Opens) (b : Base k α β a),
      b ∈ branchSet k α β a ∧ IsGenericPoint b (closure (branchSet k α β a)) ∧ b ∈ V ∧
      (∀ y ∈ branchSet k α β a, y ∈ V →
        Single (projection k α β a) (ramificationSet k α β a) y) ∧
      ∀ (E : Type u) [Field E] [Algebra k E] (B : Inputs E α β (Model.inputRanks α β a)),
        input k (a := a) B (IsLocalRing.closedPoint E) ∈ branchSet k α β a →
        input k (a := a) B (IsLocalRing.closedPoint E) ∈ V →
        ∃! H : SolutionsGr E α β, Critical (d := fun i => Fintype.card β - a i) H B := by
  obtain ⟨-,-,x,hx,-,g,-,-,-,-,-,E,_,_,T,rfl,hu,-⟩ :=
    generic_branch_theorem k hk hm pos cap total h
  let := projection_proper k α β a
  let := base_structure_lfp k α β a
  let := LocallyOfFiniteType.isLocallyNoetherian
    (CategoryTheory.Limits.prod.fst : Base k α β a ⟶ Spec ↧k)
  obtain ⟨V,hv,s⟩ := single_near (projection k α β a) _ g hu.generic_single
  refine ⟨V,_,?_,g,hv,s,fun F _ _ B hb he => single_plane k hk cap total B hb (s _ hb he)⟩
  rw [← image_eq_branch]
  exact ⟨_,hx,rfl⟩

end Schubert.Divisorial
