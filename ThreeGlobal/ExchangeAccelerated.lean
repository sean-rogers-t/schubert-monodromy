module

public import ThreeGlobal.ExchangeAlgorithmWrapNormalize
public import ThreeGlobal.ExchangeOpposite
public import ThreeGlobal.ExchangeDegreeProof
public import ThreeGlobal.ExchangeRecoverOrder

/-!
# Accelerated partition algorithm and group statistics

The shortcuts are optional. Each replacement of a residual computation
has an equality proof on every input, including invalid lists. The
fallback recovers the action from ordinary degree certificates.
-/

@[expose] public section
namespace ThreePlane.Compute

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Exchange.Wreath ThreePlane.Duality
open ThreePlane.Exchange.Algorithm.Extension

/-- Opposite-flag obstruction and complementary pairs. -/
def terminal (k m : ℕ) (l : Partitions) : Answer :=
  match oppositeProbe k m l with
  | some a => a
  | none => Row.fromDegree k m l

theorem terminal_eq : terminal = classify := by
  funext k m l
  rw [terminal]
  split
  next h => exact (oppositeProbe_sound h).symm
  exact Row.fromDegree_eq ..

/-- Validate before trimming. Remove every recognized iterated extension
before invoking the general degree solver. -/
def accelerated (k m : ℕ) (l : Partitions) : Answer :=
  match validate k m l with
  | some e => .invalid e
  | none => accelerate terminal (k+1) k m (l.map trim)

theorem accelerated_eq (k m : ℕ) (l : Partitions) :
    accelerated k m l = classify k m l := by
  rw [accelerated,terminal_eq]
  exact normalized_eq k m l

/-- Group statistics omit the fields for an empty or invalid input. -/
def statistics : Answer → Option (ℕ × List ℕ × ℕ)
  | .positive d xs => some (d,towerCounts xs,towerOrder xs)
  | _ => none

variable {k m d : ℕ} {l : Partitions} {xs : List (ℕ × ℕ)}

theorem statistics_correct (K : Type) [Field K] [CharZero K]
    (h : classify k m l = .positive d xs) :
    let a := rows k l
    let n := k + m
    let C := pairCount K n m a
    let ord := imageOrder (geometricAction K n m a)
    statistics (classify k m l) = some (genericDegree K n m a,pairValencies k C,ord) ∧
      imageOrder (incidenceAction K n m a) = ord := by
  obtain ⟨v,pos,dd,g,i⟩ := (classify_positive K ..).mp h
  let s := ((validInput_iff ..).mp v).2
  have dec := (decodePairs_flags K s xs).mpr g
  rw [decodePairs,pairCount_zero,dd,ite_eq_right pos.ne'] at dec
  have ordered := (decodeCounts_eq_some_iff.mp dec).2
  change statistics (classify k m l) = some (_,_,_) ∧ _ = _
  rw [h,statistics,dd,g.order,i.order,ordered]
  exact ⟨rfl,rfl⟩

end ThreePlane.Compute
