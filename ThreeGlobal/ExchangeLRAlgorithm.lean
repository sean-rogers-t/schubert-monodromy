module

public import ThreeGlobal.ExchangeLRAnswer
public import ThreeGlobal.ExchangeLRPublicCost
public import ThreeGlobal.ExchangeLROrbit
public import ThreeGlobal.ExchangeLRVolume
public import ThreeGlobal.ExchangeLRPivotBits
public import ThreeGlobal.ExchangeLRSignedBound
public import ThreeGlobal.ExchangeLRMetric
public import ThreeGlobal.ExchangeLRRangeSize
public import ThreeGlobal.ExchangeLRHybridRun

/-! The Littlewood–Richardson monodromy solver and its arithmetic estimates. -/

@[expose] public section
namespace ThreePlane.Compute.LR

open ThreePlane.Exchange

/-- In two rows the charge for the chosen evaluator is at most the
smaller of the grouped-leaf and scan bounds. Filter empty weights first. -/
theorem signed_charge (t : List ℕ) :
    Signed.adaptive t = count t ∧
      let u := t.filter (0 < ·)
      Signed.charge u ≤ min (u.sum + 1) (∏ a ∈ u.toFinset, (u.count a + 1)) * u.length := by
  refine ⟨Signed.adaptive_eq t,?_⟩
  dsimp only
  rw [← Signed.work_eq]
  exact Signed.charge_bound _

/-- Simultaneous bounds for the route used by the two-row dispatcher. -/
theorem adaptive_charge (t : List ℕ) :
    Plan.solve t = count t ∧
      let u := t.filter (0 < ·)
      Plan.charge u ≤ (2*u.length+1) * min (count t) (u.sum / 4 + 1) ∧
      Plan.charge u ≤ Signed.work u * u.length ∧
      Plan.charge u ≤ Signed.MITM.traffic u * u.length := by
  refine ⟨Plan.solve_eq t,?_⟩
  have h := Plan.simultaneous (t.filter (0 < ·))
  rw [count_filter_pos] at h
  exact h

/-- The public algorithm, including every terminal request following
a failed simplification, with the stated LR recurrence charges.
Validation, simplification and implementation overhead are separate. -/
theorem bounded_algorithm (k m : ℕ) (l : List (List ℕ)) :
    (Trace.main k m l).1 = algorithm k m l ∧
    algorithm k m l = classify k m l ∧
    (Trace.main k m l).2.length ≤ min (min k m / 2) (l.length / 4) + 1 ∧
    Trace.charge k m l ≤ Trace.bound k m l.length :=
  ⟨Trace.main_eq ..,algorithm_eq ..,(Trace.main_le ..).1,Trace.charge_le ..⟩

end ThreePlane.Compute.LR
