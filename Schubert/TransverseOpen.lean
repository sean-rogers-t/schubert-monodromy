module

public import Schubert.TransverseCount

@[expose] public section

/-! # The actual transverse condition is the finite étale open -/

noncomputable section
namespace Schubert.Divisorial
open CategoryTheory hiding forget
open AlgebraicGeometry Module Relative Global FrameMap FrameInputs Intrinsic
open Reindex Augmented MvPolynomial

universe u
variable {α β ι K : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (k : Type u) [Field k] [Algebra k K]

open IsLocalRing

def unbranched (α β : Type u) [Fintype α] [Fintype β] (a : ι → ℕ) :
    (Base k α β a).Opens where
  carrier := {y | ∃ V : (Base k α β a).Opens, y ∈ V ∧ Etale (projection k α β a ∣_ V) ∧
    V ≤ finiteOpen k α β a}
  is_open' := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro y ⟨V,hy,hv,hf⟩
    exact ⟨V,fun z hz => ⟨V,hz,hv,hf⟩,V.isOpen,hy⟩

variable [IsAlgClosed K]     (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk cap total in
theorem transverse_iff (B : Inputs K α β (Model.inputRanks α β a)) :
    (∀ H : Solutions (Fintype.card α) (underlying B),
      (∀ i, finrank K (H.val ⊓ (B i).toSubmodule : Submodule K _) = 1) ∧
        Intrinsic.Regular H.val (underlying B)) ↔
    input k (a:=a) B (closedPoint K) ∈ unbranched k α β a := by
  refine ⟨transverse_neighborhood k hk cap total B,?_⟩
  rintro ⟨V,hv,et,hf⟩
  have fin : FiniteGeometric B := by
    have mem := hf hv
    change (input k (a:=a) B ≫ down k α β a) (closedPoint K) ∈ (problem α β a).finiteLocus at mem
    rw [input_down] at mem
    exact ((problem α β a).finite_inputs_iff B).mp mem
  let dim := Nat.add_pos_left hk (Fintype.card β)
  have lines := ((finite_fiber_iff B dim).mp (fin.rational B)).2
  intro H
  refine ⟨lines H,?_⟩
  obtain ⟨p,rfl⟩ := (finiteForget B dim (fin.rational B)).surjective H
  let T : Data K α β a := ⟨B,p⟩
  have lt : ∀ i, finrank K (T.2.1.toSubmodule ⊓ (T.1 i).toSubmodule : Submodule K _) = 1 :=
    lines (finiteForget B dim (fin.rational B) p)
  apply (etale_iff_regular k hk cap total dim T lt).mp
  have hm : point k T ∈ ProperOpen.etalePart (projection k α β a) := by
    apply ProperOpen.preimage_etale _ V et
    change projection k α β a (point k T) ∈ V
    rw [project_point]
    exact hv
  refine ⟨_,?_,ProperOpen.etale_part _⟩
  rintro _ ⟨z,rfl⟩
  rw [Subsingleton.elim z (closedPoint K)]
  exact hm


end Schubert.Divisorial
