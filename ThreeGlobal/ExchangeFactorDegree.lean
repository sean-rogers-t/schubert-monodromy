module

public import Mathlib.Data.Nat.Prime.Basic

/-! A composite degree admits an ordered pair of nontrivial factors.
The two factors can be chosen distinct unless the degree is a prime square. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

variable {d : ℕ}

private theorem ordered_prime_factor (hd : 1 ≤ d) (one : d ≠ 1) (np : ¬ Nat.Prime d) :
    ∃ p b : ℕ, Nat.Prime p ∧ p ≤ b ∧ d = p*b :=
  ⟨d.minFac,d / d.minFac,Nat.minFac_prime one,Nat.minFac_le_div hd np,
    (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm⟩

theorem no_factor_iff (hd : 1 ≤ d) :
    ¬(∃ A B : ℕ, 2 ≤ A ∧ A ≤ B ∧ d = A*B) ↔ d = 1 ∨ Nat.Prime d := by
  constructor
  · intro none
    refine or_iff_not_imp_left.mpr fun one => ?_
    by_contra np
    obtain ⟨p,b,hp,le,eq⟩ := ordered_prime_factor hd one np
    exact none ⟨p,b,hp.two_le,le,eq⟩
  rintro (one|prime) ⟨A,B,ha,le,eq⟩
  · have := Nat.mul_le_mul ha (ha.trans le)
    omega
  exact Nat.not_prime_of_mul_eq eq.symm (by omega) (by omega) prime

theorem no_strict_factor_iff (hd : 1 ≤ d) :
    ¬(∃ A B : ℕ, 2 ≤ A ∧ A < B ∧ d = A*B) ↔
      d = 1 ∨ Nat.Prime d ∨ ∃ p : ℕ, Nat.Prime p ∧ d = p*p := by
  rw [← or_assoc]
  constructor
  · intro none
    refine or_iff_not_imp_left.mpr fun composite => ?_
    obtain ⟨p,b,hp,le,eq⟩ := ordered_prime_factor hd
      (fun h => composite (.inl h)) (fun h => composite (.inr h))
    have same : p = b := le_antisymm le (le_of_not_gt fun lt => none ⟨p,b,hp.two_le,lt,eq⟩)
    exact ⟨p,hp,by rwa [← same] at eq⟩
  rintro (simple|⟨p,hp,sq⟩) ⟨A,B,ha,lt,eq⟩
  · exact (no_factor_iff hd).mpr simple ⟨A,B,ha,lt.le,eq⟩
  obtain ⟨a,b⟩ := (hp.mul_eq_prime_sq_iff (x := A) (y := B) (by omega) (by omega)).mp
    (eq.symm.trans (sq.trans (pow_two p).symm))
  exact lt.ne (a.trans b.symm)

end ThreePlane.Exchange.Wreath.Local
