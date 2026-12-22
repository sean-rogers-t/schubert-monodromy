module

public import Schubert.PenMain
public import Schubert.PenSwapChart

@[expose] public section

/-! # Local monodromy on the same cover

For every actual branch value and every neighborhood of it, a loop
inside that neighborhood exchanges precisely two sheets. This
corollary uses the open square chart, independently of the normal
subgroup argument for the global permutation group.
-/

noncomputable section
namespace Schubert.OneInput
open Topology PenFlag PenMember FrameMap Analytic Global
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    {i : ι} {P : Flag ℂ α β a i} {d : ℕ}

theorem PencilTheorem.local_transposition (h : PencilTheorem P d)
    (cov : IsCoveringMap (restriction P)) (b : Base P) (hb : b ∈ branchValues P)
    (W : Set (Base P)) (hw : W ∈ 𝓝 b) :
    ∃ y : ordinaryBase P, ∃ γ : Path y y, (∀ t, (γ t).val ∈ W) ∧
      (cov.monodromyPerm y (.of (.mk γ))).IsSwap := by
  obtain ⟨_,_,count⟩ := h.monodromy
  obtain ⟨_,simple,num,branch,_⟩ := h.simple b hb
  have := simple.1
  have fin : Finite (projection P ⁻¹' {b}) := Finite.of_equiv _ (allSolutions P b).symm
  have sz : Nat.card (projection P ⁻¹' {b}) + 1 = d := by
    rw [Nat.card_congr (allSolutions P b)]
    exact num
  obtain ⟨y,γ,stay,sw⟩ := local_swap cov (continuous_projection P) h.finite
    (fun y => ⟨(count y).1,(count y).2.1⟩) b fin sz branch W hw
  refine ⟨y,γ,stay,?_⟩
  convert! sw using 1

/-- In degree one the entire projection is a homeomorphism. -/
theorem PencilTheorem.degree_one (h : PencilTheorem P 1) :
    ∃ e : Total P ≃ₜ Base P, ⇑e = projection P := by
  have ht (b : Base P) : b ∈ ordinaryBase P := by
    by_contra hb
    exact (lt_irrefl 1) (h.nonempty_iff.mp ⟨b,hb⟩)
  obtain ⟨_,_,count⟩ := h.monodromy
  have card (b : Base P) : Nat.card (projection P ⁻¹' {b}) = 1 := by
    rw [← (count ⟨b,ht b⟩).2.1]
    exact Nat.card_congr (PenMotion.fiberEquiv (projection P) (ordinaryBase P) ⟨b,ht b⟩).symm
  have bij : Function.Bijective (projection P) := by
    constructor
    · intro x y he
      have := (Nat.card_eq_one_iff_unique.mp (card (projection P y))).1
      exact congrArg Subtype.val (Subsingleton.elim
        (⟨x,he⟩ : projection P ⁻¹' {projection P y}) ⟨y,rfl⟩)
    · intro b
      obtain ⟨u⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (projection P ⁻¹' {b}) by
        rw [card]; exact Nat.one_pos)).1
      exact ⟨u.val,u.property⟩
  exact ⟨(Equiv.ofBijective _ bij).toHomeomorphOfContinuousClosed
    (continuous_projection P) h.proper.isClosedMap,rfl⟩

end Schubert.OneInput
