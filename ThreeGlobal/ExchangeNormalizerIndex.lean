module

public import ThreeGlobal.ExchangeNormalizerUniform

/-!
# The relative normalizer index and the number of distinct images

Each balanced nonsingleton layer contributes one orientation to the
normalizer, regardless of the number of its parents. Conjugation by
pair-preserving permutations identifies precisely these choices.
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

/-- Count the balanced layers of subset size at least two, once each. -/
def mirrorLayers : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (N,j) :: xs => (if mirrorLevel N j then 1 else 0) + mirrorLayers xs

theorem Tower.mirrorLayers_le (a : Tower π xs) : mirrorLayers xs ≤ mirrorCount xs := by
  induction a with
  | point _ => exact le_rfl
  | @layer G Ω Q I Λ _ _ _ _ π q j e ys prev lo hi s ih =>
    have := prev.full.nonempty
    have pos : 0 < towerDegree ys := prev.degree ▸ Nat.card_pos (α := I)
    rw [mirrorLayers,mirrorCount]
    split <;> omega

theorem Numbering.normalizer_size (a : Numbering π xs z) :
    Nat.card (pairNormalizer π) = 2 ^ mirrorLayers xs * imageOrder π := by
  induction a with
  | @point G Ω _ π one =>
    obtain ⟨x,hx⟩ := one
    have eq : pairNormalizer π = π.range := by
      refine le_antisymm ?_ (range_le_pairNormalizer _)
      intro p _
      exact ⟨1,Perm.ext fun y => (hx _).trans (hx _).symm⟩
    rw [eq,mirrorLayers,pow_zero,one_mul,imageOrder]
  | @layer G Ω Q I Λ _ _ _ _ π q j e ys w prev lo hi s ih =>
    have := subset_nontrivial lo hi
    have := prev.tower.full.nonempty
    obtain ⟨C,_,nc,c,k⟩ := Coordinates.subset_coordinates lo hi
    rw [prev.normalizer_step lo hi s k,k.uniform_count I lo hi,nc,ih,
      s.imageOrder (subsetAction_injective lo (by omega)),mirrorLayers,pow_add]
    exact mul_mul_mul_comm _ _ _ _

theorem Tower.normalizer_index (a : Tower π xs) :
    π.range.relIndex (pairNormalizer π) = 2 ^ mirrorLayers xs := by
  obtain ⟨z,h⟩ := a.numbering
  apply Nat.eq_of_mul_eq_mul_right (m := imageOrder π)
  · rw [a.order]
    exact towerOrder_pos _
  have eq := Subgroup.relIndex_mul_card π.range (pairNormalizer π)
  rw [inf_eq_left.mpr (range_le_pairNormalizer _),h.normalizer_size] at eq
  exact eq

theorem Tower.conjugacy_index (a : Tower π xs) :
    (pairNormalizer π).relIndex (pairClosure π) = 2 ^ (mirrorCount xs - mirrorLayers xs) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ mirrorLayers xs from pow_pos (by decide) _)
  have eq := Subgroup.relIndex_mul_relIndex _ _ _ (range_le_pairNormalizer π)
    (pairNormalizer_le π)
  rw [a.normalizer_index,a.pair_index] at eq
  rw [eq,mul_comm,Nat.pow_sub_mul_pow _ a.mirrorLayers_le]

/-- Distinct subgroups obtained from the image by conjugating with
permutations preserving each ordered-pair orbit. -/
theorem Tower.conjugates (a : Tower π xs) :
    (pairConjugates π).ncard = 2 ^ (mirrorCount xs - mirrorLayers xs) :=
  (pairConjugates_ncard _).trans a.conjugacy_index

end ThreePlane.Exchange.Wreath
