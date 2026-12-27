module

public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Small gaps force the smaller alphabet side to divide 24

Put b = a+k+1, with 2 ≤ k ≤ 4. A proposed tail with
4 times its count equal to abt has a | 24, by cancelling b and
reducing the remaining rising factorial modulo a. The cutoff on t
then eliminates all these divisors.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

variable {a k t : ℕ}

private theorem cancel_tail (h : 4 * (a+(k+1)).choose a = a*(a+(k+1))*t) :
    4 * (a+1).ascFactorial k = (k+1).factorial * a * t := by
  have r := Nat.ascFactorial_eq_factorial_mul_choose a (k+1)
  rw [Nat.ascFactorial_succ,show a+1+k=a+(k+1) by omega,← Nat.choose_symm_add] at r
  apply Nat.eq_of_mul_eq_mul_left (show 0 < a+(k+1) by omega)
  calc
    _ = 4 * ((a+(k+1)) * (a+1).ascFactorial k) := by ring
    _ = (k+1).factorial * (4 * (a+(k+1)).choose a) := by rw [r]; ring
    _ = _ := by rw [h]; ring

private theorem residue (a k : ℕ) :
    ∃ u, (a+1).ascFactorial k = a*u + k.factorial := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨(a+1+k)*u + k.factorial,?_⟩
    rw [Nat.ascFactorial_succ,Nat.factorial_succ,hu]
    ring

private theorem divisor (hk : k ≤ 4)
    (h : 4 * (a+1).ascFactorial k = (k+1).factorial * a * t) : a ∣ 24 := by
  obtain ⟨u,hu⟩ := residue a k
  obtain ⟨c,hc⟩ := Nat.factorial_dvd_factorial hk
  change 24 = k.factorial * c at hc
  have eq : a*(u*c) + 24 = a*(6*(k+1)*t) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by decide)
    calc
      _ = 4 * (a+1).ascFactorial k * c := by rw [hu,hc]; ring
      _ = (k.factorial * c) * ((k+1)*a*t) := by rw [h,Nat.factorial_succ]; ring
      _ = _ := by rw [← hc]; ring
  exact (Nat.dvd_add_right (dvd_mul_right a (u*c))).mp (eq.symm ▸ dvd_mul_right _ _)

private theorem candidates (ha : 3 ≤ a) (dvd : a ∣ 24) :
    a = 3 ∨ a = 4 ∨ a = 6 ∨ a = 8 ∨ a = 12 ∨ a = 24 := by
  have bound := Nat.le_of_dvd (show 0 < 24 by decide) dvd
  have check : ∀ x : Fin 25, 3 ≤ x.val → x.val ∣ 24 →
      x.val = 3 ∨ x.val = 4 ∨ x.val = 6 ∨ x.val = 8 ∨ x.val = 12 ∨ x.val = 24 := by decide
  exact check ⟨a,by omega⟩ ha dvd

/-- The last five large-gap candidates. Evaluating at the possible a
first makes the product equation linear in q once p is fixed. -/
theorem tail_middle {p q : ℕ} (hp : 2 ≤ p) (ha : p < a)
    (pair : (k = 5 ∧ a ≤ 6) ∨ (k = 6 ∧ a = 3))
    (eq : p*q = a*(a+(k+1)))
    (h : 4 * (a+(k+1)).choose a = a*(a+(k+1))*((p-1)*(q-1))) : False := by
  have force := cancel_tail h
  clear h
  have pa : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  have cases : (k = 5 ∧ (a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6)) ∨
      (k = 6 ∧ a = 3) := by omega
  rcases cases with ⟨rfl,rfl|rfl|rfl|rfl⟩|⟨rfl,rfl⟩ <;>
    rcases pa with rfl|rfl|rfl|rfl <;>
    simp only [Nat.ascFactorial,Nat.factorial,Nat.reduceMul,Nat.reduceAdd,
      Nat.reduceSub] at force eq <;> omega

theorem tail_low (ha : 3 ≤ a) (hk : 2 ≤ k) (small : k ≤ 4)
    (cut : a*(a+(k+1)) ≤ 2*(t+1))
    (h : 4 * (a+(k+1)).choose a = a*(a+(k+1))*t) : False := by
  have force := cancel_tail h
  have test := candidates ha (divisor small force)
  have gaps : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  clear h
  rcases gaps with rfl|rfl|rfl <;>
    rcases test with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Nat.ascFactorial,Nat.factorial,Nat.reduceMul,Nat.reduceAdd] at force cut <;>
    omega

end ThreePlane.Exchange.Wreath.Unordered
