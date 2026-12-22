module

public import Schubert.BKPBalance

/-! # How the branch count depends on the choice of moving condition -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

open BGen BCut

/-- The difference is the sum of nonnegative weights, after putting
the two distinguished entries first. -/
theorem gain_formula (hk : 2 ≤ k) (a : Fin s → ℕ)
    (cap : ∀ l, a l ≤ m) {i j : Fin s} (hi : 0 < a i) (lt : a i < a j) :
    let x := pair hk (show a i ≤ a j - 1 by omega) (show a j - 1 < m by have := cap j; omega)
    ∃ (n : ℕ) (c : Fin n → ℕ),
      g k m (reduced a j) - g k m (reduced a i) = gain c x (rect k m) ∧
      (g k m (reduced a i) < g k m (reduced a j) ↔ Witness c x (rect k m)) := by
  let := (⟨by omega⟩ : NeZero k)
  intro x
  obtain ⟨n,c,hj,hi'⟩ := reorder k m a (i:=j) (j:=i) (by rintro rfl; omega)
  have p : a i ≤ a j - 1 := by omega
  have b : a j - 1 < m := by have := cap j; omega
  have q := transfer hk hi p b c
  rw [Nat.sub_add_cancel (by omega)] at q
  have eq : g k m (reduced a j) - g k m (reduced a i) = gain c x (rect k m) := by
    rw [hj,hi']
    exact q
  exact ⟨n,c,eq,by rw [← sub_pos,eq,gain_positive]⟩

theorem moving_mono (hk : 0 < k) (hm : 0 < m) (a : Fin s → ℕ)
    (pos : ∀ l, 0 < a l) (cap : ∀ l, a l ≤ m)
    (total : ∑ l, a l = k*m) (i j : Fin s) (le : a i ≤ a j) :
    g k m (reduced a i) ≤ g k m (reduced a j) := by
  let := (⟨hk.ne'⟩ : NeZero k)
  rcases le.eq_or_lt with eq|lt
  · exact (same_size k m a i j eq).le
  by_cases h : 2 ≤ k
  · obtain ⟨n,c,e,_⟩ := gain_formula h a cap (pos i) lt
    rw [← sub_nonneg,e]
    exact gain_nonneg _ _ _
  obtain rfl : k = 1 := by omega
  rw [one_row a hm pos cap total i,one_row a hm pos cap total j]

end Schubert.KP

namespace Schubert.Special
open KP BGen BCut Presentation PenFlag OneInput

/-- At fixed special Schubert problem, a larger moving codimension gives
weakly larger genus and weakly more branch values. Both equalities hold
together. Each slot retains the stationary-first quantifier. -/
theorem one_input_compare (k m s : ℕ) (a : Fin s → ℕ)
    (hk : 0 < k) (hm : 0 < m)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m) :
    let d := number k m a
    ∃ γ B : Fin s → ℕ,
      (∀ i, (γ i : ℤ) = g k m (BCut.reduced a i) ∧ (B i : ℤ) = 2 * half k m a i ∧
        BGen.InOrder (α:=Fin k) (β:=Fin m) (a:=a) i d (γ i) (B i)) ∧
      ∀ i j, a i ≤ a j → γ i ≤ γ j ∧ B i ≤ B j ∧
        B j = B i + 2 * (γ j - γ i) ∧ (γ i = γ j ↔ B i = B j) := by
  intro d
  choose γ B hs using one_input_genus k m s a hk hm pos cap total
  refine ⟨γ,B,fun i => ⟨(hs i).1,(hs i).2.1,(hs i).2.2.2.1⟩,?_⟩
  intro i j le
  have cmp := moving_mono hk hm a pos cap total i j le
  rw [← (hs i).1,← (hs j).1] at cmp
  have hi := (hs i).2.2.1
  have hj := (hs j).2.2.1
  omega

end Schubert.Special
