module

public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Large gaps force the last count above the second

After choosing two distinguished letters the comparison uses
(x+d choose x) and (x+2 choose 2) squared, for x = a−2 and d = b−a.
At d ≥ 6 the ratio does not decrease with x ≥ 1.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

private theorem next_pair (x : ℕ) :
    (x+3).choose 2 * (x+1) = (x+2).choose 2 * (x+3) := by
  rw [Nat.choose_mul_succ_eq (x+2) 2,show x+2+1-2 = x+1 by omega]

private theorem next_ratio {x d : ℕ} (hx : 1 ≤ x) (hd : 6 ≤ d) :
    (x+3)*(x+3) ≤ (x+d+1)*(x+1) := by
  calc
    _ ≤ (x+3)*(x+3) + 2*(x-1) := Nat.le_add_right _ _
    _ = (x+6+1)*(x+1) := by
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hx
      rw [Nat.add_sub_cancel_left]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private theorem next_large {x d : ℕ} (hx : 1 ≤ x) (hd : 6 ≤ d)
    (base : (x+2).choose 2 * (x+2).choose 2 ≤ (x+d).choose x) :
    (x+3).choose 2 * (x+3).choose 2 ≤ (x+1+d).choose (x+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (x+1)*(x+1) from Nat.mul_pos (Nat.succ_pos x) (Nat.succ_pos x))
  calc
    _ = ((x+3).choose 2 * (x+1)) * ((x+3).choose 2 * (x+1)) := by ring
    _ = (x+2).choose 2 * (x+2).choose 2 * ((x+3)*(x+3)) := by rw [next_pair]; ring
    _ ≤ (x+d).choose x * ((x+d+1)*(x+1)) := Nat.mul_le_mul base (next_ratio hx hd)
    _ = (x+d+1) * (x+d).choose x * (x+1) := by ring
    _ = _ := by rw [Nat.add_one_mul_choose_eq,show x+1+d=x+d+1 by omega,Nat.mul_assoc]

private theorem large {x d s t : ℕ} (hs : 1 ≤ s) (ht : 6 ≤ t)
    (base : (s+2).choose 2 * (s+2).choose 2 ≤ (s+t).choose s)
    (hx : s ≤ x) (hd : t ≤ d) :
    (x+2).choose 2 * (x+2).choose 2 ≤ (x+d).choose x := by
  induction x, hx using Nat.le_induction with
  | base => exact base.trans (Nat.choose_le_choose _ (by omega))
  | succ x le ih => exact next_large (hs.trans le) (ht.trans hd) ih

/-- If the last entry is below the second, all gaps of at least six
lie in two short ranges. -/
theorem tail_large {a d : ℕ} (ha : 3 ≤ a) (hd : 6 ≤ d)
    (less : (a+d).choose a < a.choose 2 * (a+d).choose 2) :
    (d = 6 ∧ a ≤ 6) ∨ (d = 7 ∧ a = 3) := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
  have eq : a = x+2 := by omega
  clear hx
  subst a
  have small : (x+d).choose x < (x+2).choose 2 * (x+2).choose 2 := by
    have h := Nat.mul_lt_mul_of_pos_right less (Nat.choose_pos (show 2 ≤ x+2 by omega))
    rw [Nat.choose_mul (by omega : 2 ≤ x+2),show x+2+d-2=x+d by omega,
      Nat.add_sub_cancel] at h
    have clean : (x+2+d).choose 2 * (x+d).choose x < (x+2+d).choose 2 *
        ((x+2).choose 2 * (x+2).choose 2) := h.trans_eq (by ring)
    exact Nat.lt_of_mul_lt_mul_left clean
  have x1 : 1 ≤ x := by omega
  by_cases hi : 8 ≤ d
  · exact (small.not_ge (large (s := 1) (t := 8) (by decide) (by decide) (by decide) x1 hi)).elim
  by_cases two : 2 ≤ x
  · by_cases seven : 7 ≤ d
    · exact (small.not_ge (large (s := 2) (t := 7) (by decide) (by decide) (by decide)
        two seven)).elim
    by_cases five : 5 ≤ x
    · exact (small.not_ge (large (s := 5) (t := 6) (by decide) (by decide) (by decide)
        five hd)).elim
    omega
  omega

end ThreePlane.Exchange.Wreath.Unordered
