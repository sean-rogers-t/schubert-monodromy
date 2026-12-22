module

public import Schubert.BKPPairShape

@[expose] public section

/-! # Comparing the first two factors of a Pieri product

After a single row of length `p`, the next strip ends in a partition with
at most two rows. It contributes to the excess term precisely when both
rows grow. Transferring one box from the second strip to the first cancels
every common term, leaving one partition at each of the two degrees.
-/

noncomputable section
namespace Schubert.KP
open Presentation Finset
open scoped Classical

variable {k m p q : ℕ}

namespace Pair

private def top (hk : 2 ≤ k) : Fin k := ⟨0, by omega⟩
private def second (hk : 2 ≤ k) : Fin k := ⟨1, by omega⟩

private def Short (y : Shape k m) : Prop := ∀ i, 1 < i.val → y.val i = 0

private theorem short_sum (hk : 2 ≤ k) (y : Shape k m) (h : Short y) :
    ∑ i, y.val i = y.val (top hk) + y.val (second hk) := by
  have ne : top hk ≠ second hk := by simp [top,second]
  rw [← sum_pair ne]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  simp only [mem_insert,mem_singleton,Fin.ext_iff,top,second] at hi
  exact h i (by omega)

private theorem twoRows_eq (hk : 2 ≤ k) (hpq : q ≤ p) (hm : p ≤ m) (y : Shape k m) :
    twoRows hk hpq hm = y ↔
    Short y ∧ y.val (top hk) = p ∧ y.val (second hk) = q := by
  constructor
  · rintro rfl
    refine ⟨?_,rfl,rfl⟩
    intro i hi
    simp only [twoRows]
    split_ifs <;> omega
  rintro ⟨tail,hp,hq⟩
  apply Subtype.ext
  funext i
  by_cases h0 : i.val = 0
  · rw [show i = top hk from Fin.ext h0]
    exact hp.symm
  by_cases h1 : i.val = 1
  · rw [show i = second hk from Fin.ext h1]
    exact hq.symm
  simp [twoRows,h0,h1,tail i (by omega)]

private def single (hk : 2 ≤ k) (hm : p ≤ m) : Shape k m :=
  twoRows hk (Nat.zero_le p) hm

private theorem single_val (hk : 2 ≤ k) (hm : p ≤ m) (i : Fin k) :
    (single hk hm).val i = if i.val = 0 then p else 0 := by
  simp [single,twoRows]

private theorem step_single (hk : 2 ≤ k) (hm : p ≤ m) (q : ℕ) (y : Shape k m) :
    Step q (single hk hm) y ↔
    Short y ∧ y.val (top hk) + y.val (second hk) = p + q ∧
      p ≤ y.val (top hk) ∧ y.val (second hk) ≤ p := by
  have wt : ∑ i, (single hk hm).val i = p := by
    have h := (twoRows_eq hk (Nat.zero_le p) hm (single hk hm)).mp rfl
    rw [short_sum hk _ h.1,h.2.1,h.2.2,add_zero]
  constructor
  · rintro ⟨le,hor,total⟩
    have tail : Short y := fun i hi => Nat.eq_zero_of_le_zero (hor (second hk) i hi)
    rw [short_sum hk _ tail,wt] at total
    exact ⟨tail,total,le (top hk),hor (top hk) (second hk) (by exact Nat.zero_lt_one)⟩
  rintro ⟨tail,total,le,hor⟩
  refine ⟨?_,?_,by rw [short_sum hk _ tail,wt,total]⟩
  · intro i
    rw [single_val]
    split
    next e => rw [show i = top hk from Fin.ext e]; exact le
    exact Nat.zero_le _
  intro i j hij
  by_cases hj : j.val = 1
  · rw [show i = top hk from Fin.ext (by change i.val = 0; omega),
        show j = second hk from Fin.ext hj]
    exact hor
  rw [tail j (by omega)]
  exact Nat.zero_le _

private theorem single_mul (hk : 2 ≤ k) (hm : p ≤ m) (M : Mat k m) (y : Shape k m) :
    (H p * M : Mat k m) (empty k m) y = M (single hk hm) y := by
  have zero : empty k m = single hk (Nat.zero_le m) := by
    apply Subtype.ext
    funext i
    simp [single_val,empty]
  have first (z : Shape k m) : Step p (empty k m) z ↔ z = single hk hm := by
    rw [zero,step_single,eq_comm (a := z),single,twoRows_eq]
    apply and_congr Iff.rfl
    omega
  simp [Matrix.mul_apply,H,first]

private theorem single_rows (hk : 2 ≤ k) (hm : p ≤ m) (y : Shape k m) (tail : Short y) :
    rows (single hk hm) y =
      (if p < y.val (top hk) then {top hk} else ∅) ∪
      (if 0 < y.val (second hk) then {second hk} else ∅) := by
  have ne : top hk ≠ second hk := by simp [top,second]
  ext i
  by_cases h0 : i = top hk
  · subst i
    have val : (single hk hm).val (top hk) = p := rfl
    split_ifs <;> simp_all [rows]
  by_cases h1 : i = second hk
  · subst i
    have val : (single hk hm).val (second hk) = 0 := rfl
    split_ifs <;> simp_all [rows]
  have hi : 1 < i.val := by
    simp only [top,second,Fin.ext_iff] at h0 h1
    omega
  split_ifs <;> simp [rows,tail i hi,h0,h1]

private theorem single_E (hk : 2 ≤ k) (hm : p ≤ m) (q : ℕ) (y : Shape k m) :
    E q (single hk hm) y =
    if Short y ∧ y.val (top hk) + y.val (second hk) = p + (q+1) ∧
      p < y.val (top hk) ∧ 0 < y.val (second hk) ∧ y.val (second hk) ≤ p
    then 1 else 0 := by
  simp only [E,Matrix.of_apply,step_single]
  by_cases h : Short y
  · have ne : top hk ≠ second hk := by simp [top,second]
    rw [single_rows hk hm y h]
    simp only [h,true_and]
    split_ifs <;> simp [ne] <;> omega
  simp [h]

end Pair

open Schubert.KP.Pair

/-- Transferring a box between the first two strips leaves the two-row
partition `(p,q)` in ordinary degree. -/
theorem pair_H (hk : 2 ≤ k) (hq : 0 < q) (hpq : q ≤ p) (hm : p < m) (y : Shape k m) :
    (H p * H q : Mat k m) (empty k m) y -
      (H (p+1) * H (q-1) : Mat k m) (empty k m) y =
      if pair hk hpq hm = y then 1 else 0 := by
  rw [single_mul hk hm.le,single_mul hk (show p+1 ≤ m from hm)]
  simp only [H,Matrix.of_apply,step_single,pair,twoRows_eq]
  by_cases h : Short y
  · simp only [h,true_and]
    split_ifs <;> omega
  simp [h]

/-- With one unit of excess, both rows must grow. The remaining
partition is `(p+1,q)`, including when `q=1` or `p+1=m`. -/
theorem pair_E (hk : 2 ≤ k) (hq : 0 < q) (hpq : q ≤ p) (hm : p < m) (y : Shape k m) :
    (H p * E q : Mat k m) (empty k m) y -
      (H (p+1) * E (q-1) : Mat k m) (empty k m) y =
      if taller hk hpq hm = y then 1 else 0 := by
  rw [single_mul hk hm.le,single_mul hk (show p+1 ≤ m from hm)]
  simp only [single_E,taller,twoRows_eq]
  by_cases h : Short y
  · simp only [h,true_and]
    split_ifs <;> omega
  simp [h]

end Schubert.KP
