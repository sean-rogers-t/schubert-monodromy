module

public import ThreeGlobal.ExchangeFourProbe
public import ThreeGlobal.ExchangeSimplify

/-! A partition solver combining closed formulas, rank reduction,
four-rectangle recognition, and the ordinary-degree algorithm. -/

@[expose] public section
namespace ThreePlane.Compute

open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension

def finish (k m : ℕ) (l : Partitions) : Answer :=
  match rowProbe k m l with
  | some a => a
  | none =>
    match oppositeProbe k m l with
    | some a => a
    | none => residual k m l

theorem finish_eq (k m : ℕ) (l : Partitions) : finish k m l = classify k m l := by
  rw [finish]
  split
  next hit => exact (rowProbe_sound hit).symm
  split
  next hit => exact (oppositeProbe_sound hit).symm
  exact residual_eq ..

/-- Avoid dimension reduction entirely on the closed row formulas.
Trim only after validation. On a smaller rectangle retry all short tests. -/
def byPartitions (k m : ℕ) (l : Partitions) : Answer :=
  match rowProbe k m l with
  | some a => a
  | none =>
    match validate k m l with
    | some e => .invalid e
    | none => Simplify.accelerate finish (k+m+1) k m (l.map trim)

theorem byPartitions_eq (k m : ℕ) (l : Partitions) :
    byPartitions k m l = classify k m l := by
  rw [byPartitions]
  split
  next h => exact (rowProbe_sound h).symm
  split
  next e h => exact ((classify_invalid ..).mpr h).symm
  next h =>
    rw [Simplify.accelerate_congr finish_eq]
    exact trim_eq ((validate_iff_validInput ..).mp h)

end ThreePlane.Compute
