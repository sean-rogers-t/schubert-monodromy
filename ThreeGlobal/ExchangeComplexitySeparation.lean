module

public import ThreeGlobal.ExchangeComplexityTicketTask

/-!
# Separation by the Euler form

If a proper meeting has central dimension a > 0, its Euler equality
requires at least m − k + a units of total width. A width w suffices
for one label if every row fits w, allowing one extra box in its first
row. Thus single boxes contribute zero to this width bound.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm

variable {ι : Type} {n k m d : ℕ}

/-- Summation by parts against an increasing arm. A lower bound on
the second vector is needed only where the first arm is positive. -/
theorem arm_bound (u v : Fin (n+1) → ℤ) (a c w : ℤ)
    (nonneg : ∀ t, 0 ≤ u t) (up : ∀ j : Fin n, u j.castSucc ≤ u j.succ)
    (last : u (Fin.last n) ≤ a) (hw : 0 ≤ w)
    (low : ∀ t, 0 < u t → c - w ≤ v t) :
    -(a*w) ≤ armForm u v c := by
  have step (j : Fin n) : u j.castSucc * (v j.succ - (c-w)) ≤
      u j.succ * (v j.succ - (c-w)) := by
    rcases eq_or_lt_of_le (up j) with h|h
    · rw [h]
    exact mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr
      (low j.succ ((nonneg _).trans_lt h)))
  have init : 0 ≤ u 0 * (v 0 - (c-w)) := by
    rcases eq_or_lt_of_le (nonneg 0) with h|h
    · rw [← h, zero_mul]
    exact mul_nonneg h.le (sub_nonneg.mpr (low 0 h))
  have bound : (∑ j : Fin n, u j.castSucc * (v j.succ - (c-w))) ≤
      ∑ t, u t * (v t - (c-w)) := by
    rw [Fin.sum_univ_succ (fun t => u t * (v t - (c-w)))]
    exact (Finset.sum_le_sum fun j _ => step j).trans (le_add_of_nonneg_left init)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at bound
  rw [Fin.sum_univ_castSucc u] at bound
  unfold armForm
  linarith only [bound, mul_le_mul_of_nonneg_right last hw]

variable [Fintype ι] {p : ι → Fin k → ℕ} {z : VectorZ ι n}

/-- A width allowance with a single extra box at the top. -/
def Width (p : ι → Fin k → ℕ) (w : ι → ℕ) : Prop :=
  ∀ i j, p i j ≤ w i + if j.val = 0 then 1 else 0

variable {w : ι → ℕ}

/-- At a positive meeting step the quotient dimension is at least
its central dimension minus this label's width allowance. -/
theorem step_bound (s : Shape p n m) (width : Width p w)
    (left : Inside.Valid (ranks (heights s) k) z)
    (right : Inside.Increasing (ranks (heights s) k - z))
    (proper : z none < k) (i : ι) (t : Fin (n+1)) (pos : 0 < z (some (i,t))) :
    (m : ℤ) - k + z none - w i ≤
      (t.val : ℤ) - (heights s i t + (heights s i t : ℤ) - z (some (i,t))) := by
  have zt : z (some (i,t)) ≤ heights s i t := (left.1 _).2
  have ht : 0 < heights s i t := by omega
  have le : heights s i t ≤ k := count_le _ _
  let j : Fin k := ⟨heights s i t - 1,by omega⟩
  have hj : j.val + 1 = heights s i t := Nat.sub_add_cancel ht
  have h := (before_count (mark_strict s i) j t).mp
    (show j.val < heights s i t by omega)
  change (mark s i j).val ≤ t.val at h
  dsimp only [mark,prescribedPivots] at h
  have wt := width i j
  have cap : (heights s i t : ℤ) - z (some (i,t)) ≤ (k : ℤ) - z none :=
    right.center i t
  split at wt <;> omega

/-- The lower bound uses only two monotonicity tests and the pointwise
bounds on the first profile. It holds without a positivity hypothesis
on the ordinary Schubert problem. -/
theorem euler_bound (s : Shape p n m) (width : Width p w)
    (left : Inside.Valid (ranks (heights s) k) z)
    (right : Inside.Increasing (ranks (heights s) k - z))
    (proper : z none < k) :
    z none * ((m : ℤ) - k + z none - ↑(∑ i, w i)) ≤
      euler z (dims ι n - (ranks (heights s) k + ranks (heights s) k - z)) := by
  let r := ranks (heights s) k
  let c := dims ι n - (r+r-z)
  have center : c none = (m : ℤ) - k + z none := by
    change (n : ℤ) - ((k : ℤ) + k - z none) = _
    have := s.size
    omega
  have each (i : ι) : -(z none * (w i : ℤ)) ≤
      armForm (fun t => z (some (i,t))) (fun t => c (some (i,t))) (c none) := by
    apply arm_bound (fun t => z (some (i,t))) (fun t => c (some (i,t)))
      (z none) (c none) (w i) (fun t => (left.1 _).1) (fun j => left.2 (i,some j))
      (left.2.center _ _) (Int.natCast_nonneg _)
    rw [center]
    exact step_bound s width left right proper i
  change _ ≤ euler z c
  rw [euler_arms,← center, mul_sub, Nat.cast_sum, Finset.mul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  exact add_le_add_right (Finset.sum_le_sum fun i _ => each i) _

private theorem valid_of_fit {v : VectorZ ι n} {e : Fin d ≃ ι}
    (h : Inside.fitsWith e v z = true) : Inside.Valid v z := by
  rw [Inside.fitsWith] at h
  split at h
  · assumption
  contradiction

/-- Necessary width for a feasible proper meeting with positive center. -/
theorem necessary (s : Shape p n m) (width : Width p w) {e : Fin d ≃ ι}
    (hit : (DP.meetings (ranks (heights s) k)).Feasible e z)
    (pos : 0 < z none) (proper : z none < k) :
    (m : ℤ) - k + z none ≤ ↑(∑ i, w i) := by
  let r := ranks (heights s) k
  change euler z (dims ι n - (r+r-z)) = 0 ∧
    Inside.fitsWith e r z = true ∧ Inside.fitsWith e (dims ι n-r) (r-z) = true at hit
  have bound := euler_bound s width (valid_of_fit hit.2.1) (valid_of_fit hit.2.2).2 proper
  by_contra! bad
  exact (lt_irrefl (0 : ℤ)) ((mul_pos pos (sub_pos.mpr bad)).trans_le (bound.trans_eq hit.1))

/-- Every positive center below k fails, independently of the LR kernel. -/
theorem miss [DecidableEq ι] (kernel : Packed.Kernel) (s : Shape p n m)
    (width : Width p w) (room : k + ∑ i, w i ≤ m) (e : Fin d ≃ ι)
    {a : ℤ} (pos : 0 < a) (proper : a < k) :
    Packed.select kernel (DP.meetings (ranks (heights s) k)) e a = none := by
  cases h : Packed.select kernel (DP.meetings (ranks (heights s) k)) e a with
  | none => rfl
  | some z =>
    obtain ⟨eq,hit⟩ := Packed.select_ok h
    have := necessary s width hit (by omega) (by omega)
    omega

end ThreePlane.Compute.LR.Separation
