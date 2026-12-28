module

public import ThreeGlobal.ExchangeLRPlan
public import ThreeGlobal.ExchangeLROrbitSmall

/-!
# Bounding the live width by the slack at the largest gap

At any cut the largest weight on either side constrains the lowest
live gap. The sum on the opposite side bounds the highest live gap.
This also gives a charge bound for the adaptive planner.
-/

@[expose] public section
namespace ThreePlane.Compute.LR

namespace Live

private theorem peak_append (l r : List ℕ) :
    (stats (l ++ r)).peak = max (stats l).peak (stats r).peak := by
  induction l with
  | nil => simp [stats]
  | cons a l ih => simp only [List.cons_append,stats,Stats.add,ih,max_assoc]

theorem width_le_slack (t : List ℕ) :
    width t ≤ t.sum / 2 + 1 - (stats t).peak := by
  rw [width_le_iff]
  rintro l r rfl
  simp only [band,total_stats,List.sum_append,peak_append]
  split <;> omega

end Live

theorem Plan.slack (l : List ℕ) :
    Plan.charge l ≤ (2*l.length+1) * (l.sum / 2 + 1 - (Live.stats l).peak) := by
  rw [Plan.charge_eq]
  exact (min_le_left ..).trans ((Live.charge_le_width l).trans
    (Nat.mul_le_mul_left _ (Live.width_le_slack l)))

namespace Orbit

/-- Closed alternative to the threshold-one scan, using only the total,
maximum and number of positive weights. No live rows are allocated. -/
def fromTwoStats (k : ℕ) (t : List ℕ) : Finset ℕ :=
  let s := Live.stats t
  let w := s.total / 2
  if s.total % 2 = 0 ∧ s.peak ≤ w then
    if 4 ≤ t.countP (0 < ·) ∧ s.peak < w then {k-2,k} else {k}
  else ∅

private theorem many_stats {t : List ℕ} {w : ℕ} (e : t.sum = 2*w) :
    1 < count t ↔ 4 ≤ t.countP (0 < ·) ∧ (Live.stats t).peak < w := by
  rw [count_many_iff e,List.countP_eq_length_filter]
  constructor
  · rintro ⟨many,strict⟩
    have ne : t ≠ [] := by rintro rfl; simp at many
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
    have pos := strict a ha
    have bound : (Live.stats t).peak ≤ w-1 := by
      rw [Live.peak_le_iff]
      intro x hx
      have := strict x hx
      omega
    exact ⟨many,by omega⟩
  rintro ⟨many,bound⟩
  exact ⟨many,fun x hx => lt_of_le_of_lt ((Live.peak_le_iff ..).mp le_rfl x hx) bound⟩

theorem fromTwoStats_eq (k : ℕ) (t : List ℕ) : fromTwoStats k t = fromTwo k t := by
  simp only [fromTwoStats,Live.total_stats,fromTwo,Live.threshold_eq]
  by_cases even : t.sum % 2 = 0
  · have e : t.sum = 2 * (t.sum / 2) := by omega
    simp only [and_iff_right even,Live.peak_le_iff,← count_pos_iff e,← many_stats e]
    rcases count t with _|(_|d) <;> simp
  have zero : count t = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨w,hw,_⟩ := (coeff_pos_iff 0 t).mp h
    omega
  simp [even,zero]

end Orbit
end ThreePlane.Compute.LR
