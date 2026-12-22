module

public import Schubert.BranchDivisors

@[expose] public section

/-! # Comparing all critical lifts over the same field-valued input -/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

theorem represented_over (v : Spec ↧K ⟶ Relative.Marked k α β a)
    (over : v ≫ toField k α β a = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    ∃ T : Data K α β a, marked k (a := a) T = v := by
  refine ⟨(problem α β a).source _ (v ≫ toAbsolute k α β a),?_⟩
  apply marked_ext
  · rw [marked_absolute,Equiv.symm_apply_apply]
  · rw [marked_field,over]

theorem input_injective : Function.Injective (input k (R:=K) (α:=α) (β:=β) (a:=a)) := by
  intro B C e
  have h := congrArg (fun v => v ≫ down k α β a) e
  rw [input_down,input_down] at h
  exact ((problem α β a).target _).symm.injective h

variable [CharZero k]
    (hk : 0 < Fintype.card α) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk cap total in
theorem critical_of_ramification {T : Data K α β a}
    (h : point k T ∈ ramificationSet k α β a) :
    Critical (d := fun i => Fintype.card β - a i) T.2.1 T.1 :=
  ⟨solution_meets (Nat.add_pos_left hk _) T.2,fun u =>
    ((ramification_point k hk cap total T).mp h).2 (GrassField.surjective_iff _ _ |>.mp u)⟩

include hk cap total in
theorem only_marked (T T' : Data K α β a) (hp : T.1 = T'.1)
    (h : point k T ∈ ramificationSet k α β a) (h' : point k T' ∈ ramificationSet k α β a)
    (unique : ∃! H : SolutionsGr K α β,
      Critical (d := fun i => Fintype.card β - a i) H T'.1) : T = T' := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have dim := Nat.add_pos_left hk (Fintype.card β)
  have c := critical_of_ramification k hk cap total h
  have e := congrArg (Critical (d := fun i => Fintype.card β - a i) T.2.1) hp
  have eq := unique.unique (e.mp c) (critical_of_ramification k hk cap total h')
  have el {A : Data K α β a} (ha : point k A ∈ ramificationSet k α β a) (i : ι) :
      (A.2.2 i).val.toSubmodule = A.2.1.toSubmodule ⊓ (A.1 i).toSubmodule := by
    have good := ((ramification_point k hk cap total A).mp ha).1
    exact Submodule.eq_of_le_of_finrank_le (A.2.2 i).property
      ((good.line_dim k dim i).trans (line_dim dim _).symm).le
  refine total_ext hp eq (fun i => Grassmannian.ext ?_)
  rw [el h,el h',eq,hp]

include hk cap total in
theorem only_lift (T : Data K α β a) (h : point k T ∈ ramificationSet k α β a)
    (unique : ∃! H : SolutionsGr K α β,
      Critical (d := fun i => Fintype.card β - a i) H T.1)
    (v : Spec ↧K ⟶ Relative.Marked k α β a)
    (hv : v (IsLocalRing.closedPoint K) ∈ ramificationSet k α β a)
    (p : v ≫ projection k α β a = marked k (a := a) T ≫ projection k α β a) :
    v = marked k (a := a) T := by
  obtain ⟨S,rfl⟩ := represented_over k v (by
    rw [toField,← Category.assoc,p,Category.assoc]
    exact marked_field k T)
  rw [marked_projection,marked_projection] at p
  rw [only_marked k hk cap total S T (input_injective k p) hv h unique]

end Schubert.Divisorial
