module

public import ThreeGlobal.ExchangeNormalizerIndex

/-!
# When the image is normal in the pair closure

The last entry in the normalized list is the outermost action. Only
that layer has a single parent. Any other balanced nonsingleton
layer gives a nonconstant choice of orientations.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters
open scoped Classical

variable {G Q Ω I Λ : Type} [Group G] [Group Q]
  {π : G →* Perm Ω} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {C : Type} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

private theorem Tower.degree_big (a : Tower π xs) (non : xs ≠ []) : 1 < towerDegree xs := by
  rw [← a.degree]
  cases a with
  | point _ => contradiction
  | @layer G Ω Q I Λ _ _ _ _ π q j e ys prev lo hi s =>
    have := prev.full.nonempty
    have := subset_nontrivial lo hi
    rw [Nat.card_congr e,Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card

theorem Tower.one_parent_iff (a : Tower π xs) :
    mirrorCount xs ≤ mirrorLayers xs ↔ ∀ k ∈ xs.dropLast, ¬ mirrorLevel k.1 k.2 := by
  induction a with
  | point _ => simp [mirrorCount,mirrorLayers]
  | @layer G Ω Q I Λ _ _ _ _ π q j e ys prev lo hi s ih =>
    by_cases empty : ys = []
    · subst ys
      simp [mirrorCount,mirrorLayers,towerDegree]
    have big := prev.degree_big empty
    have bound := prev.mirrorLayers_le
    rw [List.dropLast_cons_of_ne_nil empty,List.forall_mem_cons,← ih,
      mirrorCount,mirrorLayers]
    split <;> simp_all only [not_true_eq_false,false_and,iff_false,not_false_eq_true,
      true_and,zero_add,not_le]
    omega

theorem Tower.normal_in_pairClosure_iff (a : Tower π xs) :
    (π.range.subgroupOf (pairClosure π)).Normal ↔
      ∀ k ∈ xs.dropLast, ¬ mirrorLevel k.1 k.2 := by
  have iff : pairClosure π ≤ Subgroup.normalizer π.range ↔ pairClosure π ≤ pairNormalizer π :=
    ⟨le_inf le_rfl,fun h => h.trans inf_le_right⟩
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer (range_le_pairClosure π),iff,
    ← Subgroup.relIndex_eq_one,a.conjugacy_index,pow_eq_one_iff_right (show (2 : ℕ) ≠ 1 by decide),
    Nat.sub_eq_zero_iff_le,a.one_parent_iff]

end ThreePlane.Exchange.Wreath
