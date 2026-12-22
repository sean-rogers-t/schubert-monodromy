module

public import Schubert.BKPSum

/-! # A singleton starts at the first row and finishes at the last row -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

theorem W_empty (y : Shape k m) : W (empty k m) y = 0 := by
  simp only [W,Matrix.of_apply]
  split
  next h =>
    apply Finset.sum_eq_zero
    intro j hj
    have u := (Finset.mem_filter.mp hj).2
    by_contra e
    have v : 0 < j.val := Nat.pos_of_ne_zero (by exact_mod_cast e)
    have l := h.2.1 ⟨0,by omega⟩ j v
    change y.val j ≤ 0 at l
    omega
  rfl

theorem W_rect (x : Shape k m) :
    W x (rect k m) = ((k:ℤ)-1) * H 1 x (rect k m) := by
  simp only [W,H,Matrix.of_apply]
  split
  next h =>
    obtain ⟨j,hj⟩ : ∃ j, x.val j < m := by
      by_contra! e
      have eq : x.val = (rect k m).val :=
        funext fun i => le_antisymm (x.property.2 i) (e i)
      have bad := h.2.2
      rw [eq] at bad
      omega
    have last : ∀ l, x.val l < m → l.val + 1 = k := by
      intro l lt
      by_contra ne
      exact lt.not_ge (h.2.1 l ⟨l.val+1, by omega⟩ (by exact Nat.lt_succ_self l.val))
    have r : rows x (rect k m) = {j} := by
      apply Finset.ext
      intro l
      rw [rows,Finset.mem_filter,Finset.mem_singleton,and_iff_right (Finset.mem_univ l)]
      change x.val l < m ↔ l = j
      exact ⟨fun lt => Fin.ext (by have := last l lt; have := last j hj; omega),
        fun e => e.symm ▸ hj⟩
    rw [r,Finset.sum_singleton,mul_one]
    have := last j hj
    omega
  simp

theorem W_first (M : Mat k m) : (W * M : Mat k m) (empty k m) (rect k m) = 0 := by
  simp [Matrix.mul_apply,W_empty]

theorem W_last (M : Mat k m) :
    (M * W : Mat k m) (empty k m) (rect k m) =
      ((k:ℤ)-1) * (M * H 1 : Mat k m) (empty k m) (rect k m) := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [W_rect]
  ring

theorem slide
    (hc : ∀ p, (H 1 : Mat k m) * H p = H p * H 1) (b : Fin s → ℕ) :
    (product b : Mat k m) * H 1 = H 1 * product b := by
  induction s with
  | zero => simp [product_zero]
  | succ s ih =>
    rw [product_succ, mul_assoc, ih, ← mul_assoc, ← hc, mul_assoc]

end Schubert.KP
