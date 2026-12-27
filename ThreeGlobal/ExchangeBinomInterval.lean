module

public import Mathlib.Data.Nat.Choose.Basic

/-!
# Interval minima of products of binomial coefficients

The ratio of adjacent entries compares (a−u)(b−u) to (u+1)².
Using the cross products avoids any division or rounding.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Unordered

private theorem ratio (a b u : ℕ) :
    (a.choose (u+1) * b.choose (u+1)) * ((u+1)*(u+1)) =
      (a.choose u * b.choose u) * ((a-u)*(b-u)) := by
  rw [Nat.mul_mul_mul_comm,Nat.choose_succ_right_eq,Nat.choose_succ_right_eq,
    Nat.mul_mul_mul_comm]

theorem interval {a b i j u : ℕ} (h : a ≤ b) (hj : j ≤ a) (lo : i ≤ u) (hi : u ≤ j) :
    min (a.choose i * b.choose i) (a.choose j * b.choose j) ≤ a.choose u * b.choose u := by
  by_cases down : (a-u)*(b-u) ≤ (u+1)*(u+1)
  · apply (min_le_right _ _).trans
    induction j, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      apply le_trans _ (ih (by omega))
      have le : (a-t)*(b-t) ≤ (t+1)*(t+1) :=
        (Nat.mul_le_mul (Nat.sub_le_sub_left ht _) (Nat.sub_le_sub_left ht _)).trans
          (down.trans (Nat.mul_self_le_mul_self (by omega)))
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos t))
      rw [ratio]
      exact Nat.mul_le_mul_left _ le
  apply (min_le_left _ _).trans
  induction lo using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ t ht ih =>
    apply le_trans _ ih
    have lt : (t+1)*(t+1) < (a-t)*(b-t) :=
      lt_of_le_of_lt (Nat.mul_self_le_mul_self (by omega : t+1 ≤ u+1))
        (lt_of_lt_of_le (lt_of_not_ge down)
          (Nat.mul_le_mul (Nat.sub_le_sub_left ht.le _) (Nat.sub_le_sub_left ht.le _)))
    have pos := Nat.mul_pos (Nat.choose_pos (show t ≤ a from ht.le.trans (hi.trans hj)))
      (Nat.choose_pos (show t ≤ b from ht.le.trans (hi.trans (hj.trans h))))
    have cmp := Nat.mul_lt_mul_of_pos_left lt pos
    rw [← ratio] at cmp
    exact (Nat.lt_of_mul_lt_mul_right cmp).le

private theorem inside {a u : ℕ} (ha : 1 ≤ a) (lo : 1 ≤ u) (hi : u < a) :
    a ≤ a.choose u := by
  have cmp := interval (le_refl a) (Nat.sub_le a 1) lo (by omega : u ≤ a-1)
  rw [Nat.choose_symm ha,Nat.choose_one_right,min_self] at cmp
  exact Nat.mul_self_le_mul_self_iff.mp cmp

theorem middle {a b u : ℕ} (ha : 2 ≤ a) (h : a ≤ b) (lo : 1 ≤ u) (hi : u < a) :
    a*b ≤ a.choose u * b.choose u :=
  Nat.mul_le_mul (inside (by omega) lo hi) (inside (by omega) lo (hi.trans_le h))

end ThreePlane.Exchange.Wreath.Unordered
