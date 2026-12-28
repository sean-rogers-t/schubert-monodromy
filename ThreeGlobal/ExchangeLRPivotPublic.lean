module

public import ThreeGlobal.ExchangeLRPivotPlan
public import ThreeGlobal.ExchangeLRPivotSharp
public import ThreeGlobal.ExchangeLRSlack
public import ThreeGlobal.ExchangeLRShiftPublic

/-! Public solver with optional removal of a largest two-row gap. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Pivot

open ThreePlane.Exchange ThreePlane.Bridge ThreePlane.Exchange.Wreath ThreePlane.Frame ThreePlane.Duality

def algorithm (k m : ℕ) (l : List (List ℕ)) : Answer :=
  if k = 2 ∨ m = 2 then
    match validate k m l with
    | some err => .invalid err
    | none =>
      let t := if k = 2 then rowWeights l else colWeights l
      Pieri.single (solve t)
  else LR.algorithm k m l

theorem algorithm_eq (k m : ℕ) (l : List (List ℕ)) :
    algorithm k m l = LR.algorithm k m l := by
  rw [algorithm]
  split
  next side =>
    split
    next err e => exact ((LR.algorithm_invalid ..).mpr e).symm
    next e =>
      have v := (validate_iff_validInput ..).mp e
      dsimp only
      split
      next r => subst k; rw [LR.algorithm_rows v,solve_eq,Plan.solve_eq]
      next r =>
        obtain rfl := side.resolve_left r
        rw [LR.algorithm_columns v,solve_eq,Plan.solve_eq]
  rfl

theorem positive (K : Type) [Field K] [CharZero K]
    (k m : ℕ) (l : List (List ℕ)) (d : ℕ) (xs : List (ℕ × ℕ)) :
    algorithm k m l = .positive d xs ↔
      ValidInput k m l ∧ 0 < d ∧ genericDegree K (k+m) m (rows k l) = d ∧
      Tower (geometricAction K (k+m) m (rows k l)) xs ∧
      Tower (incidenceAction K (k+m) m (rows k l)) xs := by
  rw [algorithm_eq,LR.algorithm_positive K]

noncomputable def total (k m : ℕ) (l : List (List ℕ)) : ℕ :=
  if k = 2 ∨ m = 2 then
    match validate k m l with
    | some _ => 0
    | none =>
      let t := if k = 2 then rowWeights l else colWeights l
      charge (t.filter (0 < ·))
  else Trace.charge k m l

theorem total_le (k m : ℕ) (l : List (List ℕ)) :
    total k m l ≤ Trace.charge k m l := by
  rw [total]
  split
  next side =>
    split
    · exact Nat.zero_le _
    next e =>
      have v := (validate_iff_validInput ..).mp e
      dsimp only
      split
      next r => subst k; rw [Trace.rows v]; exact charge_le _
      next r =>
        obtain rfl := side.resolve_left r
        rw [Trace.columns v r]
        exact charge_le _
  exact le_rfl

theorem bounded (k m : ℕ) (l : List (List ℕ)) :
    algorithm k m l = classify k m l ∧
    total k m l ≤ Trace.sideFactor (min k m) * (l.length+1)^2 *
      (k+m+1)^(2*Fast.Cost.heightLimit (min k m)) :=
  ⟨(algorithm_eq ..).trans (LR.algorithm_eq ..),(total_le ..).trans (Trace.charge_le_pow ..)⟩

theorem simultaneous (t : List ℕ) (ht : 3 ≤ t.length) :
    charge t ≤ (2*t.length+1) * min (count t) (t.sum / 2 + 1 - peak t) ∧
    charge t ≤ (smallGaps t).length.succ ^ (smallGaps t).toFinset.card * (t.length-1) ∧
    charge t ≤ Signed.MITM.traffic (smallGaps t) * (t.length-1) := by
  have old := charge_le t
  have pre := (Plan.simultaneous t).1.trans (Nat.mul_le_mul_left _ (min_le_left ..))
  have s := Plan.slack t
  constructor
  · rcases le_total (count t) (t.sum / 2 + 1 - peak t) with le | le
    · rw [min_eq_left le]; exact old.trans pre
    rw [min_eq_right le]; exact old.trans s
  exact ⟨(active_bound t ht).1.trans (Nat.mul_le_mul_right _ (Signed.work_le_degrees _)),
    (active_bound t ht).2⟩

end ThreePlane.Compute.LR.Pivot
