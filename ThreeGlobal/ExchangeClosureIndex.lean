module

public import ThreeGlobal.ExchangeClosureMirror

/-!
# Exact index of the permutation image in the 2-closure

At a balanced layer with subset size at least two, every parent
contributes one independent orientation bit. The number of parents
is the degree of the outer tower, the tail in the list convention.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

open Equiv Letters
open scoped Classical

variable {G Ω : Type} [Group G] {π : G →* Perm Ω}
  {z : Ω → Ω → ℕ} {xs : List (ℕ × ℕ)}

/-- Count the parents where exchange numbers leave complementation
undetermined. The innermost fiber is at the head of the list. -/
def mirrorCount : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (N,j) :: xs => (if mirrorLevel N j then towerDegree xs else 0) + mirrorCount xs

theorem Tower.no_mirrors (a : Tower π xs) :
    mirrorCount xs = 0 ↔ ∀ k ∈ xs, ¬ mirrorLevel k.1 k.2 := by
  induction a with
  | point _ => simp [mirrorCount]
  | @layer G Ω Q I Λ _ _ _ _ π q j e ys prev lo hi s ih =>
    have := prev.full.nonempty
    have pos : 0 < towerDegree ys := prev.degree ▸ Nat.card_pos (α := I)
    rw [mirrorCount,Nat.add_eq_zero_iff,ih,List.forall_mem_cons]
    split_ifs with h
    · simp [pos.ne',h]
    simp [h]

theorem Numbering.pair_size (a : Numbering π xs z) :
    Nat.card (pairClosure π) = 2 ^ mirrorCount xs * imageOrder π := by
  induction a with
  | @point G Ω _ π one =>
    obtain ⟨x,hx⟩ := one
    have eq : pairClosure π = π.range := by
      refine le_antisymm ?_ (range_le_pairClosure _)
      intro p _
      exact ⟨1,Perm.ext fun y => (hx _).trans (hx _).symm⟩
    rw [eq,mirrorCount,pow_zero,one_mul,imageOrder]
  | @layer G Ω Q I Λ _ _ _ _ π q j e ys w prev lo hi s ih =>
    have := subset_nontrivial lo hi
    have local_size := Isometries.local_count lo hi
    rw [(Numbering.layer prev lo hi s).closure_size,prev.isometry_step,local_size,
      ← prev.closure_size,ih,s.imageOrder (subsetAction_injective lo (by omega)),
      prev.tower.degree,mirrorCount,mul_pow,pow_add]
    split_ifs
    · exact mul_mul_mul_comm _ _ _ _
    rw [one_pow,pow_zero]
    exact mul_mul_mul_comm _ _ _ _

/-- The formula uses the image subgroup in the original permutation
group. No faithfulness assumption on the acting group is needed. -/
theorem Tower.pair_index (a : Tower π xs) :
    π.range.relIndex (pairClosure π) = 2 ^ mirrorCount xs := by
  obtain ⟨z,h⟩ := a.numbering
  apply Nat.eq_of_mul_eq_mul_right (m := imageOrder π)
  · rw [a.order]
    exact towerOrder_pos _
  have eq := Subgroup.relIndex_mul_card π.range (pairClosure π)
  rw [inf_eq_left.mpr (range_le_pairClosure _),h.pair_size] at eq
  exact eq

/-- Ordered pairs determine the entire permutation image exactly
when no balanced nonsingleton subset layer occurs. -/
theorem Tower.pair_closed_iff (a : Tower π xs) :
    pairClosure π = π.range ↔ ∀ k ∈ xs, ¬ mirrorLevel k.1 k.2 := by
  rw [← a.no_mirrors,← pow_eq_one_iff_right (show (2 : ℕ) ≠ 1 by decide),← a.pair_index,
    Subgroup.relIndex_eq_one]
  exact ⟨fun e => e.le,fun h => le_antisymm h (range_le_pairClosure _)⟩

theorem Tower.pairs_suffice (a : Tower π xs) :
    (∀ σ : Perm Ω, (∀ x y, ∃ g, π g x = σ x ∧ π g y = σ y) → ∃ g, π g = σ) ↔
    ∀ k ∈ xs, ¬ mirrorLevel k.1 k.2 := by
  rw [← a.pair_closed_iff]
  exact ⟨fun h => le_antisymm (fun σ t => h σ t) (range_le_pairClosure _),
    fun eq _ t => eq.le t⟩

end ThreePlane.Exchange.Wreath
