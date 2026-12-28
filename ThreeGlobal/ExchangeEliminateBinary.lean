module

public import Mathlib.Data.Nat.Log

/-!
# Bounded binary search on a threshold predicate

When the inclusive interval has width w, log₂(w)+1 levels suffice,
including width zero. The second component counts predicate calls.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

def bisect (p : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo,0)
  | _+1, lo, 0 => (lo,0)
  | t+1, lo, w+1 =>
    let mid := lo + (w/2+1)
    let next := if p mid then bisect p t mid (w - w/2) else bisect p t lo (w/2)
    (next.1,next.2+1)

theorem bisect_spec {p : ℕ → Bool} {d : ℕ} (h : ∀ i, p i = true ↔ i ≤ d)
    (fuel lo w : ℕ) (bd : w < 2^fuel) (low : lo ≤ d) (high : d ≤ lo+w) :
    (bisect p fuel lo w).1 = d ∧ (bisect p fuel lo w).2 ≤ fuel := by
  induction fuel generalizing lo w with
  | zero =>
    rw [Nat.pow_zero] at bd
    simp only [bisect]
    omega
  | succ n ih =>
    cases w with
    | zero =>
      simp only [bisect]
      omega
    | succ w =>
      rw [Nat.pow_succ] at bd
      simp only [bisect,h]
      split
      · obtain ⟨a,b⟩ := ih (lo+(w/2+1)) (w-w/2) (by omega) (by omega) (by omega)
        exact ⟨a,Nat.succ_le_succ b⟩
      · obtain ⟨a,b⟩ := ih lo (w/2) (by omega) low (by omega)
        exact ⟨a,Nat.succ_le_succ b⟩

def binary (p : ℕ → Bool) (upper : ℕ) : ℕ × ℕ :=
  bisect p (upper.log2+1) 0 upper

theorem binary_spec {p : ℕ → Bool} {d : ℕ} (h : ∀ i, p i = true ↔ i ≤ d)
    {u : ℕ} (hu : d ≤ u) :
    (binary p u).1 = d ∧ (binary p u).2 ≤ u.log2 + 1 := by
  exact bisect_spec h _ 0 u
    (by rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) _)
    (Nat.zero_le _) (by simpa using hu)

end ThreePlane.Compute.Eliminate
