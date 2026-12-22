module

public import Schubert.GrassCritical

@[expose] public section

/-!
# Realizing a balanced label assignment in the moving incidence chart

For each condition the tail columns are the coordinate vectors whose
labels are absent from its block. The equation for a label b now sees
just the mark when b is present. Testing this on the marks assigned to
b kills one whole row of a vector in the kernel of the augmented matrix.
The argument works even when some tails have length zero.
-/

noncomputable section
namespace Schubert.Witness
open Matrix Augmented FrameMap FrameInputs

section Tail

variable {β : Type*} [Fintype β] {n : ℕ}

/-- Use the coordinate inclusion of the complement of the block.
The zero rows are indexed by the block itself. -/
theorem exists_tail (K : Type*) [Field K] (c : Fin n ↪ β) :
    ∃ B : Matrix β (Fin (Fintype.card β - n)) K,
      Function.Injective B.mulVec ∧
      ∀ b ∈ Set.range c, ∀ x, (B *ᵥ x) b = 0 := by
  classical
  have card : Fintype.card ↥(Set.range c)ᶜ = Fintype.card β - n := by
    rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq card).symm
  let B : Matrix β (Fin (Fintype.card β - n)) K :=
    Matrix.of fun b j => if (e j).val = b then 1 else 0
  have test (x : Fin (Fintype.card β - n) → K) (j : Fin (Fintype.card β - n)) :
      (B *ᵥ x) (e j).val = x j := by
    simp [B, mulVec, dotProduct, ite_mul, Subtype.val_inj]
  refine ⟨B, ?_, ?_⟩
  · intro x y h
    funext j
    rw [← test x j, ← test y j, h]
  · intro b hb x
    have absent (j : Fin (Fintype.card β - n)) : (e j).val ≠ b :=
      fun h => (e j).property (h.symm ▸ hb)
    simp [B, mulVec, dotProduct, absent]

end Tail

variable {K α β ι : Type*} [Field K] [Fintype α] [Fintype β] [Fintype ι]
    {a : ι → ℕ} (color : ∀ i, Fin (a i) ↪ β) (v : ι → α → K)
    (B : ∀ i, Matrix β (Fin (Fintype.card β - a i)) K)
    (covers : ∀ b : β, ∀ w : α → K, (∀ i, b ∈ Set.range (color i) → w ⬝ᵥ v i = 0) → w = 0)
    (tails : ∀ i, Function.Injective (B i).mulVec)
    (vanish : ∀ i, ∀ b ∈ Set.range (color i), ∀ x, (B i *ᵥ x) b = 0)

include covers tails vanish in
omit [Fintype ι] in
theorem kernel_zero (z : Block K α β a)
    (h : ∀ i, z.1 *ᵥ v i + B i *ᵥ z.2 i = 0) : z = 0 := by
  have hm : z.1 = 0 := by
    ext b r
    apply congrFun (covers b (z.1 b) ?_) r
    intro i hi
    have hi' := congrFun (h i) b
    rw [Pi.add_apply, vanish i b hi, add_zero] at hi'
    exact hi'
  refine Prod.ext hm ?_
  funext i
  apply tails i
  have hi := h i
  rw [hm, zero_mulVec, zero_add] at hi
  exact hi.trans (mulVec_zero _).symm

variable [DecidableEq β] [DecidableEq ι]

include covers tails vanish in
theorem raw_injective (e : (ι × β) ≃ Out α β ι a) :
    Function.Injective (raw e v B).mulVec := by
  change Function.Injective (raw e v B).mulVecLin
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z, rfl⟩ := (pack e).surjective x
  have hz : z = 0 := by
    apply kernel_zero color v B covers tails vanish
    intro i
    funext b
    exact (raw_apply e v B z i b).symm.trans (congrFun hx (i,b))
  rw [hz, map_zero]

end Schubert.Witness
