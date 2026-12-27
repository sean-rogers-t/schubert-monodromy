module

public import ThreeGlobal.ExchangeRecoverRank
public import ThreeGlobal.ExchangeValency

/-!
# Numbering ordered-pair orbits from the inside outward

A numbering labels the diagonal by zero and the successive subsets by
how many letters change. It makes no assertion about a metric yet.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Wreath

open Equiv Letters Finset
open scoped Classical

variable {G Q H Ω Ψ I J Λ : Type} [Group G] [Group Q] [Group H]
  {π : G →* Perm Ω} {ρ : H →* Perm Ψ} {q : Q →* Perm I}
  {z : Ω → Ω → ℕ} {w : I → I → ℕ} {xs : List (ℕ × ℕ)}
  {j : ℕ} {e : Ω ≃ I × Subsets Λ j}

def exchanges (e : Ω ≃ I × Subsets Λ j) (x y : Ω) : ℕ :=
  ((e x).2.val \ (e y).2.val).card

theorem exchanges_le (e : Ω ≃ I × Subsets Λ j) (x y : Ω) :
    exchanges e x y ≤ j := (card_le_card sdiff_subset).trans_eq (e x).2.prop

theorem exchanges_zero (e : Ω ≃ I × Subsets Λ j) {x y : Ω}
    (h : (e x).1 = (e y).1) : exchanges e x y = 0 ↔ x = y := by
  constructor
  · intro a
    have le := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp a)
    exact e.injective (Prod.ext h (Subtype.ext
      (eq_of_subset_of_card_le le ((e y).2.prop.trans (e x).2.prop.symm).le)))
  rintro rfl
  simp [exchanges]

def stepNumber (e : Ω ≃ I × Subsets Λ j) (w : I → I → ℕ) (x y : Ω) : ℕ :=
  if (e x).1 = (e y).1 then exchanges e x y else j + w (e x).1 (e y).1

/-- Each layer has its own set of exchange numbers and shifts the
positive labels of the quotient by its subset size. -/
inductive Numbering : {G Ω : Type} → [Group G] → (G →* Perm Ω) →
    List (ℕ × ℕ) → (Ω → Ω → ℕ) → Prop
  | point {G Ω : Type} [Group G] {π : G →* Perm Ω} (one : ∃ x : Ω, ∀ y, y = x) :
      Numbering π [] (fun _ _ => 0)
  | layer {G Ω Q I Λ : Type} [Group G] [Group Q] [Fintype I] [Fintype Λ]
      {π : G →* Perm Ω} {q : Q →* Perm I} {j : ℕ} {e : Ω ≃ I × Subsets Λ j}
      {xs : List (ℕ × ℕ)} {w : I → I → ℕ}
      (prev : Numbering q xs w) (lo : 1 ≤ j) (hi : 2*j ≤ Fintype.card Λ)
      (s : Exact π q (subsetAction Λ j) e ⊥) :
      Numbering π ((Fintype.card Λ,j) :: xs) (stepNumber e w)

namespace Numbering

theorem tower (a : Numbering π xs z) : Tower π xs := by
  induction a with
  | point one => exact .point one
  | layer _ lo hi s ih => exact .layer ih lo hi s

theorem zero (a : Numbering π xs z) (x y) : z x y = 0 ↔ x = y := by
  induction a with
  | point one =>
    obtain ⟨t,h⟩ := one
    exact iff_of_true rfl ((h x).trans (h y).symm)
  | layer _ lo _ _ _ =>
    rw [stepNumber]
    split_ifs with h
    · exact exchanges_zero _ h
    exact iff_of_false (by omega) (fun a => h (a ▸ rfl))

theorem bound (a : Numbering π xs z) (x y) : z x y ≤ offDiagonal xs := by
  induction a with
  | point _ => exact Nat.zero_le _
  | @layer _ _ _ _ _ _ _ _ _ _ _ k e ys w _ _ _ _ ih =>
    have := ih (e x).1 (e y).1
    have := exchanges_le e x y
    change _ ≤ k + offDiagonal ys
    rw [stepNumber]
    split_ifs <;> omega

end Numbering

end ThreePlane.Exchange.Wreath
