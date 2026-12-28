module

public import ThreeGlobal.ExchangeLRFast
public import ThreeGlobal.ExchangeLRPlan

/-! Adaptive two-row / two-column count and rank-oriented general dispatch. -/

@[expose] public section
namespace ThreePlane.Compute.LR

open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension

variable {k m : ℕ} {l : Partitions} {ans : Answer}

/-- Always validate the original labels before padding, trimming or transposing.
The two-row and two-column branches have no search for mixed ranks. -/
def small (k m : ℕ) (l : Partitions) : Option Answer :=
  match validate k m l with
  | some err => some (.invalid err)
  | none =>
    if k = 2 then some (Pieri.single (Plan.solve (rowWeights l)))
    else if m = 2 then some (Pieri.single (Plan.solve (colWeights l)))
    else rowProbe k m l

theorem small_sound (h : small k m l = some ans) :
    classify k m l = ans := by
  rw [small] at h
  split at h
  next err he => cases h; exact (classify_invalid ..).mpr he
  next hv =>
    have v := (validate_iff_validInput ..).mp hv
    split at h
    next e =>
      subst k
      cases h
      rw [Plan.solve_eq]
      exact classify_rows_eq jump v
    split at h
    next e =>
      subst m
      cases h
      rw [Plan.solve_eq]
      exact classify_cols_eq jump v
    exact rowProbe_sound h

/-- Keep the smaller side as the row count in the general LR calculation. -/
def orient (k m : ℕ) (l : Partitions) : Answer :=
  match validate k m l with
  | some err => .invalid err
  | none =>
    if m < k then Fast.fromPartitions m k (Simplify.dual k m l)
    else Fast.fromPartitions k m l

theorem orient_eq (k m : ℕ) (l : Partitions) :
    orient k m l = classify k m l := by
  rw [orient]
  split
  next err he => exact ((classify_invalid ..).mpr he).symm
  next hv =>
    split
    · rw [Fast.fromPartitions_eq,Simplify.classify_dual ((validate_iff_validInput ..).mp hv)]
    exact Fast.fromPartitions_eq ..

def terminal (k m : ℕ) (l : Partitions) : Answer :=
  match small k m l with
  | some a => a
  | none =>
    match oppositeProbe k m l with
    | some a => a
    | none => orient k m l

theorem terminal_eq (k m : ℕ) (l : Partitions) :
    terminal k m l = classify k m l := by
  rw [terminal]
  split
  next hit => exact (small_sound hit).symm
  split
  next hit => exact (oppositeProbe_sound hit).symm
  exact orient_eq ..

def algorithm (k m : ℕ) (l : Partitions) : Answer :=
  match small k m l with
  | some a => a
  | none => Simplify.accelerate terminal (k+m+1) k m (l.map trim)

theorem algorithm_eq (k m : ℕ) (l : Partitions) :
    algorithm k m l = classify k m l := by
  rw [algorithm]
  split
  next h => exact (small_sound h).symm
  next h =>
    rw [Simplify.accelerate_congr terminal_eq]
    apply trim_eq
    apply (validate_iff_validInput ..).mp
    rw [small] at h
    split at h <;> first | contradiction | assumption

end ThreePlane.Compute.LR
