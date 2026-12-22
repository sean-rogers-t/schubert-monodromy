module

public import Schubert.BKPChoice

/-! # The ordinary degree after raising the larger condition

When the first strip fills a row, the second strip can add boxes
only in the next row. A first strip one box wider is impossible.
This includes the boundary case in the two-strip comparison.
-/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation Finset
open scoped Classical

variable {k m x y s : ℕ}

private theorem flat_step (u v : Shape k m) (r : Fin k) (p : ℕ)
    (hu : ∀ i, u.val i = if i < r then m else 0) :
    Step p u v ↔ ∀ i, v.val i = u.val i + if i = r then p else 0 := by
  constructor
  · intro h
    have same (i : Fin k) (ne : i ≠ r) : v.val i = u.val i := by
      apply le_antisymm _ (h.1 i)
      rcases lt_or_gt_of_ne ne with l|l
      · rw [hu,ite_eq_left l]
        exact v.property.2 i
      have e := h.2.1 r i l
      rw [hu,ite_eq_right (lt_irrefl r)] at e
      exact e.trans (Nat.zero_le _)
    intro i
    by_cases e : i = r
    · subst i
      rw [ite_eq_left rfl]
      have tot := h.2.2
      rw [← add_sum_erase _ _ (mem_univ r),← add_sum_erase _ u.val (mem_univ r)] at tot
      have eq : ∑ i ∈ univ.erase r, v.val i = ∑ i ∈ univ.erase r, u.val i :=
        sum_congr rfl fun i hi => same i (mem_erase.mp hi).1
      rw [eq] at tot
      omega
    simp [e,same i e]
  intro h
  refine ⟨fun i => by rw [h]; exact Nat.le_add_right _ _,?_,?_⟩
  · intro i j hij
    by_cases hj : j = r
    · have hi : i ≠ r := by omega
      have eq : v.val i = u.val i := by simp [h,hi]
      exact (v.property.1 hij.le).trans_eq eq
    rw [h,ite_eq_right hj,add_zero]
    exact u.property.1 hij.le
  simp [h,sum_add_distrib]

private theorem full_pair (hk : 2 ≤ k) (hy : y ≤ m) (v : Shape k m) :
    (H m * H y : Mat k m) (empty k m) v -
      (H (m+1) * H (y-1) : Mat k m) (empty k m) v =
      if twoRows hk hy le_rfl = v then 1 else 0 := by
  let r : Fin k := ⟨0,by omega⟩
  let t : Fin k := ⟨1,by omega⟩
  let u : Shape k m := twoRows hk (Nat.zero_le m) le_rfl
  have e (i : Fin k) : (empty k m).val i = if i < r then m else 0 := by
    simp [empty,r,Fin.lt_def]
  have f (i : Fin k) : u.val i = if i < t then m else 0 := by
    simp [u,t,twoRows,Fin.lt_def]
  have first (w : Shape k m) : Step m (empty k m) w ↔ w = u := by
    rw [flat_step _ _ r _ e,Subtype.ext_iff,funext_iff]
    simp [u,twoRows,empty,r,Fin.ext_iff]
  have big (w : Shape k m) : ¬Step (m+1) (empty k m) w := by
    intro h
    have l := (flat_step _ _ r _ e).mp h r
    rw [ite_eq_left rfl] at l
    have := w.property.2 r
    omega
  have next : Step y u v ↔ twoRows hk hy le_rfl = v := by
    rw [flat_step _ _ t _ f,eq_comm,Subtype.ext_iff,funext_iff]
    refine forall_congr' fun i => ?_
    simp only [u,twoRows,t,Fin.ext_iff]
    split_ifs <;> omega
  simp only [Matrix.mul_apply,H,Matrix.of_apply,first,big,ite_false,zero_mul,sum_const_zero,
    sub_zero,ite_mul,one_mul,sum_ite_eq',mem_univ,ite_true,next]

private theorem two_number (k m x y : ℕ) (c : Fin s → ℕ) :
    (number k m (two x y c) : ℤ) =
      ((H x * H y) * product c : Mat k m) (empty k m) (rect k m) := by
  rw [← product_number,product_succ,product_succ]
  simp [two,mul_assoc]

theorem raised_entry (hk : 2 ≤ k) (hy : 0 < y) (lt : y < x) (hx : x ≤ m)
    (c : Fin s → ℕ) :
    (Presentation.number k m (two x y c) : ℤ) - Presentation.number k m (two (x+1) (y-1) c) =
      product c (taller hk (show y ≤ x-1 by omega) (show x-1 < m by omega)) (rect k m) := by
  rw [two_number,two_number]
  have u : taller hk (show y ≤ x-1 by omega) (show x-1 < m by omega) =
      twoRows hk lt.le hx := by
    apply Subtype.ext
    funext i
    simp [taller,twoRows,Nat.sub_add_cancel (show 1 ≤ x by omega)]
  rw [u]
  apply diff_apply
  intro v
  rcases hx.eq_or_lt with rfl|h
  · exact full_pair hk lt.le v
  exact pair_H hk hy lt.le h v

end Schubert.KP
