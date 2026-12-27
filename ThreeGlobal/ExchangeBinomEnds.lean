module

public import ThreeGlobal.ExchangeBinomInterval

/-!
# End entries and equality in the range b ≥ a+3
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Unordered

private theorem growth {a : ℕ} (ha : 3 ≤ a) : 6*a < (a+1)*(a+2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_right_comm 3 n 1,Nat.add_right_comm 3 n 2,Nat.add_mul,
    Nat.mul_add n]
  omega

theorem six_pred_le {a : ℕ} (ha : 3 ≤ a) : 6*(a-1) ≤ (a+1)*a := by
  by_cases eq : a = 3
  · subst a
    decide
  have h := growth (by omega : 3 ≤ a-1)
  rw [show a-1+2 = a+1 by omega,show a-1+1 = a by omega,Nat.mul_comm a] at h
  exact h.le

private theorem six_three (a : ℕ) :
    6*(a+2).choose 3 = a*((a+1)*(a+2)) := by
  have h : (a+2)*(a+1).choose 2 = (a+2).choose 3 * 3 :=
    Nat.add_one_mul_choose_eq (a+1) 2
  calc
    _ = 2*((a+2).choose 3 * 3) := by rw [show 6 = 2*3 by decide]; ac_rfl
    _ = (a+2)*(2*(a+1).choose 2) := by rw [← h,Nat.mul_left_comm]
    _ = _ := by rw [Nat.two_mul_choose_two,Nat.add_sub_cancel]; ac_rfl

private theorem strict_three {a b : ℕ} (ha : 3 ≤ a) (h : a+3 ≤ b) :
    a*b < b.choose a := by
  have low : a*a < (a+2).choose 3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 6)
    rw [six_three,Nat.mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (growth ha) (by omega)
  have small : a*a < (b-1).choose (a-1) := by
    apply lt_of_lt_of_le _ (Nat.choose_le_choose _ (by omega : a+2 ≤ b-1))
    rw [Nat.choose_symm_of_eq_add (by omega : a+2 = a-1+3)]
    exact low
  have eq : b * (b-1).choose (a-1) = b.choose a * a := by
    have t := Nat.add_one_mul_choose_eq (b-1) (a-1)
    rwa [show b-1+1 = b by omega,show a-1+1 = a by omega] at t
  have cmp := Nat.mul_lt_mul_of_pos_left small (by omega : 0 < b)
  rw [eq,← Nat.mul_assoc,Nat.mul_comm b a] at cmp
  exact Nat.lt_of_mul_lt_mul_right cmp

theorem high_last {a b : ℕ} (ha : 2 ≤ a) (h : a+3 ≤ b) :
    a*b ≤ b.choose a ∧ (a*b = b.choose a ↔ a=2 ∧ b=5) := by
  by_cases hb : b = 5
  · obtain rfl : a = 2 := by omega
    subst b
    decide
  have lt : a*b < b.choose a := by
    by_cases eq : a = 2
    · subst a
      have t := Nat.mul_lt_mul_of_pos_left (by omega : 4 < b-1) (by omega : 0 < b)
      rw [← Nat.two_mul_choose_two] at t
      omega
    exact strict_three (by omega) h
  exact ⟨lt.le,iff_of_false lt.ne (fun h => hb h.2)⟩

theorem high_second {a b : ℕ} (ha : 2 ≤ a) (h : a+3 ≤ b) :
    a*b ≤ a.choose 2 * b.choose 2 ∧ (a*b = a.choose 2 * b.choose 2 ↔ a=2 ∧ b=5) := by
  by_cases hb : b = 5
  · obtain rfl : a = 2 := by omega
    subst b
    decide
  have mul : 4*(a.choose 2 * b.choose 2) = a*b * ((a-1)*(b-1)) := by
    rw [show 4 = 2*2 by decide,Nat.mul_mul_mul_comm,Nat.two_mul_choose_two,
      Nat.two_mul_choose_two,Nat.mul_mul_mul_comm]
  have strict : 4 < (a-1)*(b-1) :=
    lt_of_lt_of_le (by omega : 4 < 1*(b-1)) (Nat.mul_le_mul_right _ (by omega))
  have cmp := Nat.mul_lt_mul_of_pos_left strict (Nat.mul_pos (by omega : 0 < a) (by omega : 0 < b))
  rw [← mul,Nat.mul_comm (a*b) 4] at cmp
  have lt := Nat.lt_of_mul_lt_mul_left cmp
  exact ⟨lt.le,iff_of_false lt.ne (fun h => hb h.2)⟩

end ThreePlane.Exchange.Wreath.Unordered
