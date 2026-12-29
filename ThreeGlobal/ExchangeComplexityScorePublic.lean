module

public import ThreeGlobal.ExchangeComplexityScoreRun
public import ThreeGlobal.ExchangeLRPivotPublic

/-!
# The public dispatcher with a replaceable general-rank core

Preserve validation, the optional pivot for two rows or columns, the
simplification path, and the orientation by the shorter side.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Score

open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension
open ThreePlane.Bridge ThreePlane.Exchange.Wreath ThreePlane.Frame ThreePlane.Duality

def orient (core : ℕ → ℕ → Partitions → Answer) (k m : ℕ) (l : Partitions) : Answer :=
  match validate k m l with
  | some err => .invalid err
  | none =>
    if m < k then core m k (Simplify.dual k m l)
    else core k m l

def terminal (core : ℕ → ℕ → Partitions → Answer) (k m : ℕ) (l : Partitions) : Answer :=
  match small k m l with
  | some a => a
  | none =>
    match oppositeProbe k m l with
    | some a => a
    | none => orient core k m l

def basic (core : ℕ → ℕ → Partitions → Answer) (k m : ℕ) (l : Partitions) : Answer :=
  match small k m l with
  | some a => a
  | none => Simplify.accelerate (terminal core) (k+m+1) k m (l.map trim)

def dispatch (core : ℕ → ℕ → Partitions → Answer) (k m : ℕ) (l : List (List ℕ)) : Answer :=
  if k = 2 ∨ m = 2 then
    match validate k m l with
    | some err => .invalid err
    | none =>
      let t := if k = 2 then rowWeights l else colWeights l
      Pieri.single (Pivot.solve t)
  else basic core k m l

variable {core : ℕ → ℕ → Partitions → Answer}

theorem dispatch_eq_pivot (ok : ∀ k m l, core k m l = classify k m l)
    (k m : ℕ) (l : Partitions) : dispatch core k m l = Pivot.algorithm k m l := by
  have eq : core = Fast.fromPartitions := by
    funext u v p
    rw [ok,Fast.fromPartitions_eq]
  rw [eq]
  rfl

theorem dispatch_eq (ok : ∀ k m l, core k m l = classify k m l)
    (k m : ℕ) (l : Partitions) : dispatch core k m l = classify k m l :=
  (dispatch_eq_pivot ok ..).trans ((Pivot.algorithm_eq ..).trans (LR.algorithm_eq ..))

def algorithm (k m : ℕ) (l : Partitions) : Answer := dispatch fromPartitions k m l

theorem algorithm_eq_pivot (k m : ℕ) (l : Partitions) :
    algorithm k m l = Pivot.algorithm k m l :=
  dispatch_eq_pivot fromPartitions_eq k m l

theorem algorithm_eq (k m : ℕ) (l : Partitions) : algorithm k m l = classify k m l :=
  dispatch_eq fromPartitions_eq k m l

theorem positive (K : Type) [Field K] [CharZero K]
    (k m : ℕ) (l : List (List ℕ)) (d : ℕ) (xs : List (ℕ × ℕ)) :
    algorithm k m l = .positive d xs ↔
      ValidInput k m l ∧ 0 < d ∧ genericDegree K (k+m) m (rows k l) = d ∧
      Tower (geometricAction K (k+m) m (rows k l)) xs ∧
      Tower (incidenceAction K (k+m) m (rows k l)) xs := by
  rw [algorithm_eq_pivot,Pivot.positive K]

end ThreePlane.Compute.LR.Score
