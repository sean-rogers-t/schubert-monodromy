module

public import ThreeGlobal.ExchangeLRLiveThreshold

/-!
# Output-sensitive two-row Littlewood–Richardson counts

Use `solve` for the unrestricted live scan. Use `limited` to learn
before allocating any rows whether the largest array will fit a
prescribed entry budget. A successful call returns the exact count.
On failure one may fall back to another method, or conclude that
the count strictly exceeds the budget.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Live

theorem stats_reverse (t : List ℕ) : stats t.reverse = stats t := by
  have h : (stats t.reverse).total = (stats t).total := by simp [total_stats]
  have e (n : ℕ) : (stats t.reverse).peak ≤ n ↔ (stats t).peak ≤ n := by
    simp [peak_le_iff]
  have k : (stats t.reverse).peak = (stats t).peak :=
    Nat.le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)
  exact congrArg₂ Stats.mk h k

theorem widest_iff (u t : List ℕ) (cap : ℕ) :
    (prepare (stats u) t).estimate.widest ≤ cap ↔
    ∀ l r, t = l ++ r → (band (stats (l.reverse ++ u)) (stats r)).len ≤ cap := by
  induction t generalizing u with
  | nil =>
    change (band (stats u) (stats [])).len ≤ cap ↔ _
    constructor
    · intro h l r e
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
      exact h
    intro h
    exact h [] [] rfl
  | cons a t ih =>
    rw [widest_cons, max_le_iff, ih]
    constructor
    · rintro ⟨h, m⟩ (_|⟨x,l⟩) r e
      · rw [List.nil_append] at e
        subst r
        exact m
      rw [List.cons_append] at e
      obtain ⟨rfl, tail⟩ := List.cons.inj e
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using h l r tail
    intro h
    refine ⟨fun l r e => ?_, h [] _ rfl⟩
    have z := h (a :: l) r (by rw [List.cons_append, e])
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using z

/-- The precomputed maximum is exact over all splits, including both ends. -/
theorem width_le_iff (t : List ℕ) (cap : ℕ) :
    width t ≤ cap ↔
    ∀ l r, t = l ++ r → (band (stats l) (stats r)).len ≤ cap := by
  rw [width, widest_iff]
  simp only [List.append_nil, stats_reverse]

theorem width_le_sum (t : List ℕ) : width t ≤ t.sum / 4 + 1 := by
  rw [width_le_iff]
  rintro l r rfl
  simp only [band, total_stats, List.sum_append]
  split <;> omega

/-- The guard depends on two summary integers on each side of every
cut. When it fails no row is allocated, even for the empty suffix. -/
def limited (cap : ℕ) (t : List ℕ) : Option ℕ :=
  let x := prepare (stats []) t
  if x.estimate.widest ≤ cap then some x.answer else none

theorem limited_eq (cap : ℕ) (t : List ℕ) :
    limited cap t = if width t ≤ cap then some (count t) else none := by
  rw [← solve_eq]
  rfl

theorem limited_none_iff (cap : ℕ) (t : List ℕ) :
    limited cap t = none ↔ cap < width t := by
  rw [limited_eq]
  split <;> simp_all

theorem limited_some_iff (cap : ℕ) (t : List ℕ) (d : ℕ) :
    limited cap t = some d ↔ width t ≤ cap ∧ count t = d := by
  rw [limited_eq]
  split <;> simp_all

theorem limited_none {cap : ℕ} {t : List ℕ} (h : limited cap t = none) :
    cap < count t :=
  lt_of_lt_of_le ((limited_none_iff ..).mp h) (width_le t)

theorem limited_some {cap d : ℕ} {t : List ℕ} (h : limited cap t = some d) :
    d = count t := ((limited_some_iff ..).mp h).2.symm

/-- Count of output entries and first-window visits, excluding the
linear work of planning and testing the array sizes. -/
def limitedCharge (cap : ℕ) (t : List ℕ) : ℕ :=
  if width t ≤ cap then charge t else 0

theorem limitedCharge_le (cap : ℕ) (t : List ℕ) :
    limitedCharge cap t ≤ (2*t.length + 1) * min cap (count t) := by
  rw [limitedCharge]
  split
  next h =>
    exact (charge_le_width t).trans (Nat.mul_le_mul_left _ (le_min h (width_le t)))
  exact Nat.zero_le _

/-- Truncate the answer at a threshold. Both oversized arrays and
excessive row sums trigger early stopping. See `trial_bounds`. -/
def capped (cap : ℕ) (t : List ℕ) : ℕ :=
  (threshold cap t).getD cap

theorem capped_eq (cap : ℕ) (t : List ℕ) : capped cap t = min cap (count t) := by
  rw [capped, threshold_eq]
  split
  next h => rw [Option.getD_some, min_eq_right h]
  next h => rw [Option.getD_none, min_eq_left (not_le.mp h).le]

/-- Evaluate the fallback only if the array budget is exceeded. -/
def withFallback (cap : ℕ) (f : List ℕ → ℕ) (t : List ℕ) : ℕ :=
  match limited cap t with
  | some d => d
  | none => f t

theorem withFallback_eq (cap : ℕ) (f : List ℕ → ℕ) (t : List ℕ)
    (h : f t = count t) : withFallback cap f t = count t := by
  rw [withFallback]
  split
  next e => exact limited_some e
  exact h

/-- A second dispatcher compares the predicted number of entries and
seed visits with a supplied work budget. Planning does not run the scan. -/
def choose (budget : ℕ) (fallback : List ℕ → ℕ) (t : List ℕ) : ℕ :=
  let x := prepare (stats []) t
  if x.estimate.work ≤ budget then x.answer else fallback t

theorem choose_eq (budget : ℕ) (fallback : List ℕ → ℕ) (t : List ℕ)
    (h : fallback t = count t) : choose budget fallback t = count t := by
  simp only [choose, ← solve_eq t] at *
  split
  · rfl
  exact h

/-- If the fallback's charge is supplied as its budget, the chosen
charge is at most both that budget and the output-sensitive bound. -/
theorem choice_bound (budget : ℕ) (t : List ℕ) :
    (if charge t ≤ budget then charge t else budget) ≤
      min budget ((2*t.length + 1) * count t) := by
  have := charge_le t
  split <;> omega

end ThreePlane.Compute.LR.Live
