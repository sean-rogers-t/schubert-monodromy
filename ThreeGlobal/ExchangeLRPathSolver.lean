module

public import ThreeGlobal.ExchangeLRPathRaw
public import ThreeGlobal.ExchangePractical

/-!
# An executable two-row and two-column extension of the classifier

Keep the existing elementary tests and the closed four-weight
formula ahead of the dynamic program. Use the new test on both the
original input and any smaller terminal rectangle reached by reduction.
-/

@[expose] public section
namespace ThreePlane.Compute.LR

open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension

variable {k m : ℕ} {l : Partitions} {ans : Answer}

def probe (k m : ℕ) (l : Partitions) : Option Answer :=
  match rowProbe k m l with
  | some a => some a
  | none =>
    if k = 2 then some (solveRows m l)
    else if m = 2 then some (solveCols k l)
    else none

theorem probe_sound (jump : Jump) (h : probe k m l = some ans) :
    classify k m l = ans := by
  unfold probe at h
  split at h
  next hit => cases h; exact rowProbe_sound hit
  split at h
  next e => subst k; cases h; exact (solveRows_eq jump ..).symm
  split at h
  next e => subst m; cases h; exact (solveCols_eq jump ..).symm
  contradiction

/-- Every two-row or two-column input is decided directly, including errors. -/
theorem probe_complete (h : k = 2 ∨ m = 2) : ∃ a, probe k m l = some a := by
  rw [probe]
  split
  · exact ⟨_,rfl⟩
  split
  · exact ⟨_,rfl⟩
  next ne => rw [ite_eq_left (h.resolve_left ne)]; exact ⟨_,rfl⟩

def finish (k m : ℕ) (l : Partitions) : Answer :=
  match probe k m l with
  | some a => a
  | none =>
    match oppositeProbe k m l with
    | some a => a
    | none => residual k m l

theorem finish_eq (jump : Jump) (k m : ℕ) (l : Partitions) :
    finish k m l = classify k m l := by
  rw [finish]
  split
  next hit => exact (probe_sound jump hit).symm
  split
  next hit => exact (oppositeProbe_sound hit).symm
  exact residual_eq ..

def byPartitions (k m : ℕ) (l : Partitions) : Answer :=
  match probe k m l with
  | some a => a
  | none =>
    match validate k m l with
    | some e => .invalid e
    | none => Simplify.accelerate finish (k+m+1) k m (l.map trim)

theorem byPartitions_eq (jump : Jump) (k m : ℕ) (l : Partitions) :
    byPartitions k m l = classify k m l := by
  rw [byPartitions]
  split
  next h => exact (probe_sound jump h).symm
  split
  next h => exact ((classify_invalid ..).mpr h).symm
  next h =>
    rw [Simplify.accelerate_congr (finish_eq jump)]
    exact trim_eq ((validate_iff_validInput ..).mp h)

theorem agrees (jump : Jump) (k m : ℕ) (l : Partitions) :
    byPartitions k m l = Compute.byPartitions k m l :=
  (byPartitions_eq jump k m l).trans (Compute.byPartitions_eq k m l).symm

end ThreePlane.Compute.LR
