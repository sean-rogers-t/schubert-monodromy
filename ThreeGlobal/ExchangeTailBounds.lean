module

public import ThreeGlobal.ExchangeDecodeFirst
import Mathlib.Tactic.Ring

/-!
# The second count at a fixed first product

Write t = (p−1)(q−1). Four times the second count is pqt.
When p is the smaller admissible factor, t strictly decreases.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

variable {a b p q : ℕ}

private theorem sum_product (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (p-1)*(q-1) + (p+q) = p*q+1 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  ring

theorem tail_cutoff (hp : 2 ≤ p) (hq : 2 ≤ q) :
    p*q ≤ 2*((p-1)*(q-1)+1) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 2+x-1 = 1+x by omega,show 2+y-1 = 1+y by omega]
  calc
    _ ≤ (2+x)*(2+y) + x*y := Nat.le_add_right _ _
    _ = _ := by ring

private theorem stricter (hp : 2 ≤ p) (ha : p < a) (hb : a+3 ≤ b)
    (hq : p+4 ≤ q) (eq : p*q = a*b) :
    (p-1)*(q-1) < (a-1)*(b-1) := by
  have area : p*(a+b) + (a-p)*(b-p) = p*(p+q) := by
    rw [Nat.mul_add p p q,eq]
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le ha.le
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (show p ≤ b by omega)
    rw [hx,hy,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    ring
  have pos : 0 < (a-p)*(b-p) := Nat.mul_pos (by omega) (by omega)
  have small : a+b < p+q := Nat.lt_of_mul_lt_mul_left (by
    show p*(a+b) < p*(p+q)
    omega)
  have l := sum_product (p := p) (q := q) (by omega) (by omega)
  have r := sum_product (p := a) (q := b) (by omega) (by omega)
  omega

/-- Under the comparison of first entries, the shorter second count
lies strictly between the first and second counts of the longer level. -/
theorem two_bounds (hp : 2 ≤ p) (ha : p < a) (hb : a+3 ≤ b)
    (hq : p+4 ≤ q) (eq : p*q = a*b) :
    a*b < p.choose 2 * q.choose 2 ∧ p.choose 2 * q.choose 2 < a.choose 2 * b.choose 2 := by
  have hv : 0 < a*b := Nat.mul_pos (by omega) (by omega)
  have five : 5 ≤ (p-1)*(q-1) := Nat.mul_le_mul
    (show 1 ≤ p-1 by omega) (show 5 ≤ q-1 by omega)
  have above := Nat.mul_lt_mul_of_pos_left (show 4 < (p-1)*(q-1) by omega) hv
  have below := Nat.mul_lt_mul_of_pos_left (stricter hp ha hb hq eq) hv
  have small := four_second_count p q
  have large := four_second_count a b
  rw [eq] at small
  omega

end ThreePlane.Exchange.Wreath.Unordered
