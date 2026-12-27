module

public import ThreeGlobal.ExchangeBinomEnds

/-!
# The middle entries in the range b ≥ a+3

It suffices to compare the entries at 2 and at a−1. Marking two
of the selected letters reduces the end comparison to a monotone
binomial coefficient with upper index b−2.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Unordered

private theorem six_pair_le {a : ℕ} (ha : 3 ≤ a) :
    6 * a.choose 2 ≤ a * (a+1).choose 2 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [Nat.mul_left_comm 2 6,Nat.two_mul_choose_two,Nat.mul_left_comm 2 a,
    Nat.two_mul_choose_two,Nat.add_sub_cancel,Nat.mul_left_comm 6 a]
  exact Nat.mul_le_mul_left _ (six_pred_le ha)

private theorem choose_four_le {a : ℕ} (ha : 3 ≤ a) :
    a.choose 2 * (a-1).choose 2 ≤ a * (a+1).choose 4 := by
  have h : (a+1).choose 4 * 6 = (a+1).choose 2 * (a-1).choose 2 := by
    rw [← show Nat.choose 4 2 = 6 by decide,Nat.choose_mul (by decide : 2 ≤ 4),
      show a+1-2 = a-1 by omega]
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 6)
  rw [Nat.mul_assoc a,h,← Nat.mul_assoc a,Nat.mul_comm _ 6,← Nat.mul_assoc 6]
  exact Nat.mul_le_mul_right _ (six_pair_le ha)

private theorem near_end {a b : ℕ} (ha : 3 ≤ a) (h : a+3 ≤ b) :
    a.choose 2 * b.choose 2 ≤ a.choose (a-1) * b.choose (a-1) := by
  have cmp : a.choose 2 * (a-1).choose 2 ≤ a * (b-2).choose (a-1-2) := by
    apply (choose_four_le ha).trans
    apply Nat.mul_le_mul_left
    rw [Nat.choose_symm_of_eq_add (by omega : a+1 = 4+(a-1-2))]
    exact Nat.choose_le_choose _ (by omega)
  rw [Nat.choose_symm (by omega : 1 ≤ a),Nat.choose_one_right]
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : 2 ≤ a-1))
  rw [Nat.mul_assoc a,Nat.choose_mul (by omega : 2 ≤ a-1),Nat.mul_left_comm a,
    Nat.mul_comm (a.choose 2),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ cmp

theorem high_middle {a b u : ℕ} (ha : 3 ≤ a) (h : a+3 ≤ b) (lo : 2 ≤ u) (hi : u < a) :
    a.choose 2 * b.choose 2 ≤ a.choose u * b.choose u := by
  have cmp := interval (by omega : a ≤ b) (Nat.sub_le a 1) lo (by omega : u ≤ a-1)
  rw [min_eq_left (near_end ha h)] at cmp
  exact cmp

end ThreePlane.Exchange.Wreath.Unordered
