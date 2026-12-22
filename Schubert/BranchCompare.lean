module

public import Schubert.CriticalUnique
public import Schubert.BranchOpen
public import Schubert.EtaleTestIntrinsic

@[expose] public section

/-! # The moving-frame critical locus equals the intrinsic ramification set -/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

def ramificationSet (α β : Type u) [Fintype α] [Fintype β] (a : ι → ℕ) :
    Set (Relative.Marked k α β a) :=
  let := projection_proper k α β a
  ProperOpen.ramification (projection k α β a)

def branchSet (α β : Type u) [Fintype α] [Fintype β] (a : ι → ℕ) :
    Set (Base k α β a) :=
  let := projection_proper k α β a
  ProperOpen.branch (projection k α β a)

theorem image_eq_branch :
    projection k α β a '' ramificationSet k α β a = branchSet k α β a := by
  let := projection_proper k α β a
  exact (ProperOpen.branch_eq _).symm

theorem ramification_iff (x : Relative.Marked k α β a) :
    x ∈ ramificationSet k α β a ↔ projection k α β a x ∈ finiteOpen k α β a ∧
      x ∉ ProperOpen.etalePart (projection k α β a) := by
  rw [← finite_open_eq]
  rfl

theorem branch_iff (y : Base k α β a) :
    y ∈ branchSet k α β a ↔ y ∈ finiteOpen k α β a ∧
      ¬ ∃ V : (Base k α β a).Opens, y ∈ V ∧ Etale (projection k α β a ∣_ V) := by
  rw [← finite_open_eq]
  rfl

theorem Good.line_dim [Infinite K] {T : Data K α β a}
    (h : Good k T) (dim : 0 < Fintype.card α + Fintype.card β) (i : ι) :
    finrank K (T.2.1.toSubmodule ⊓ (T.1 i).toSubmodule : Submodule K _) = 1 :=
  ((finite_fiber_iff _ dim).mp (((good_iff k _).mp h).rational _)).2
    ⟨_,solution_dim T.2.1,solution_meets dim T.2⟩ i

variable [CharZero k]
    (hk : 0 < Fintype.card α) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk cap total in
theorem ramification_point (T : Data K α β a) :
    point k T ∈ ramificationSet k α β a ↔ Good k T ∧ Singular T := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [ramification_iff]
  refine and_congr_right fun h => ?_
  have dim := Nat.add_pos_left hk (Fintype.card β)
  have e := etale_iff_regular k hk cap total dim T (Good.line_dim k h dim)
  unfold Singular
  rw [← e]
  apply not_congr
  constructor
  · rintro ⟨U,hu,he⟩
    refine ⟨U,?_,he⟩
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim y (IsLocalRing.closedPoint K)]
    exact hu
  · rintro ⟨U,hu,he⟩
    exact ⟨U,hu ⟨_,rfl⟩,he⟩

include hk cap total in
theorem locus_eq : locus k α β a = ramificationSet k α β a := by
  ext x
  constructor
  · rintro ⟨K,_,_,T,rfl,hg,hs⟩
    exact (ramification_point k hk cap total T).mpr ⟨hg,hs⟩
  · obtain ⟨K,_,_,T,rfl⟩ := marked_fields_cover k x
    intro h
    exact ⟨K,inferInstance,inferInstance,T,rfl,(ramification_point k hk cap total T).mp h⟩

end Schubert.Divisorial
