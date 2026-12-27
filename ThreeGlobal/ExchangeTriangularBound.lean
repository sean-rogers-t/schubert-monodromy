module

public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# The second entry compared to twice the first

When the shorter block starts at p q, its last entry reaches twice
that size in two ranges. The two monotonicity steps propagate the
inequality from (9,12) and (2,9) along a diagonal and then a row.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

variable {a p q : ℕ}


private theorem diagonal (hp : 1 ≤ p) (hq : p+3 ≤ q) (large : 2*(p*q) ≤ q.choose p) :
    2*((p+1)*(q+1)) ≤ (q+1).choose (p+1) := by
  have sq : (p+1)*(p+1) ≤ p*q := calc
    _ ≤ p*(p+3) := by
      rw [show (p+1)*(p+1) = p*p+2*p+1 by ring,show p*(p+3) = p*p+3*p by ring]
      omega
    _ ≤ _ := Nat.mul_le_mul_left p hq
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p+1 by omega)
  calc
    _ = (q+1) * (2 * ((p+1)*(p+1))) := by ring
    _ ≤ (q+1) * q.choose p := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left 2 sq).trans large)
    _ = _ := Nat.add_one_mul_choose_eq _ _

private theorem horizontal (hp : 1 ≤ p) (hq : p ≤ q) (large : 2*(p*q) ≤ q.choose p) :
    2*(p*(q+1)) ≤ (q+1).choose p := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q+1-p by omega)
  calc
    _ ≤ 2*(p*(q+1)) * q := Nat.mul_le_mul_left _ (by omega)
    _ = (2*(p*q)) * (q+1) := by ring
    _ ≤ q.choose p * (q+1) := Nat.mul_le_mul_right _ large
    _ = _ := Nat.choose_mul_succ_eq q p

private theorem propagate {k d : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d)
    (seed : 2*(k*(k+d)) ≤ (k+d).choose k) (hp : k ≤ p) (hq : p+d ≤ q) :
    2*(p*q) ≤ q.choose p := by
  have start (b : ℕ) (hb : k ≤ b) : 2*(b*(b+d)) ≤ (b+d).choose b := by
    induction b, hb using Nat.le_induction with
    | base => exact seed
    | succ b hb ih =>
      rw [show b+1+d = b+d+1 by omega]
      exact diagonal (by omega) (by omega) ih
  induction q,hq using Nat.le_induction with
  | base => exact start p hp
  | succ q hq ih => exact horizontal (by omega) (by omega) ih

private theorem quadratic_entry (h : 8 ≤ (p-1)*(q-1)) :
    2*(p*q) ≤ p.choose 2 * q.choose 2 := by
  have twice (n : ℕ) : n.choose 2 * 2 = n * (n-1) := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq n 1
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4 by decide)
  calc
    _ = p*q*8 := by ring
    _ ≤ p*q*((p-1)*(q-1)) := Nat.mul_le_mul_left _ h
    _ = (p*(p-1)) * (q*(q-1)) := by ring
    _ = _ := by rw [← twice,← twice]; ring

theorem second_bounds (hp : 2 ≤ p) (hq : p+3 ≤ q)
    (low : min (p.choose 2 * q.choose 2) (q.choose p) < 2*(p*q)) :
    p ≤ 8 ∧ q ≤ p+6 := by
  constructor
  · apply le_of_not_gt
    intro big
    have first : 8 ≤ (p-1)*(q-1) :=
      (show 8 ≤ 8*1 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
    exact low.not_ge (le_min (quadratic_entry first)
      (propagate (k := 9) (d := 3) (by decide) (by decide) (by decide) big hq))
  apply le_of_not_gt
  intro big
  have first : 8 ≤ (p-1)*(q-1) :=
    (show 8 ≤ 1*8 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
  exact low.not_ge (le_min (quadratic_entry first)
    (propagate (k := 2) (d := 7) (by decide) (by decide) (by decide) hp big))

end ThreePlane.Exchange.Wreath.Unordered
