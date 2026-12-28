module

public import ThreeGlobal.ExchangeStarTest
public import ThreeGlobal.ExchangeDoublingReplay
public import ThreeGlobal.ExchangeClassifier

/-! Recover valencies directly with a separate center for each distance. -/

@[expose] public section
namespace ThreePlane.Compute.Star

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath

variable {ι : Type} [Fintype ι] {k m n c i : ℕ} {a : ι → Fin k → ℕ}

open Eliminate

variable [Encodable ι]

def neighbors (s : Shape a n m) (i : ℕ) : ℕ × ℕ :=
  double (test n m a i) (double_stops (test_iff ℚ s i))

theorem neighbors_exact (K : Type) [Field K] [CharZero K] (s : Shape a n m) (i : ℕ) :
    let v := pairCount K n m a (i+1) / pairCount K n m a 0
    (neighbors s i).1 = v ∧
      (neighbors s i).2 = (if v = 0 then 1 else 2*v.log2+2) :=
  double_exact (test_iff K s i) _

def solve (s : Shape a n m) : Answer × ℕ :=
  if Row.test n m a 1 none then
    let bins := (List.range k).map (neighbors s)
    (answer (decodeCounts ((bins.map Prod.fst).filter (· != 0))),
      1 + (bins.map Prod.snd).sum)
  else (.zero,1)

theorem solve_eq (s : Shape a n m) : (solve s).1 = answer (compute s) := by
  rw [solve,compute,funext (count_eq ℚ s),decodePairs]
  split
  next yes =>
    have pos := (Row.threshold ℚ s 1).mp yes
    rw [pairCount_zero,ite_eq_right (show genericDegree ℚ n m a ≠ 0 by omega)]
    simp only [List.map_map,pairValencies]
    have eq : Prod.fst ∘ neighbors s =
        fun i => pairCount ℚ n m a (i+1) / pairCount ℚ n m a 0 :=
      funext fun i => (neighbors_exact ℚ s i).1
    rw [eq]
  next no =>
    have := mt (Row.threshold ℚ s 1).mpr no
    rw [pairCount_zero,ite_eq_left (show genericDegree ℚ n m a = 0 by omega)]
    rfl

def byStars (k m : ℕ) (l : List (List ℕ)) : Answer × ℕ :=
  match h : validate k m l with
  | some e => (.invalid e,0)
  | none => solve ((validate_eq_none_iff ..).mp h).2

theorem byStars_eq (k m : ℕ) (l : List (List ℕ)) :
    (byStars k m l).1 = classify k m l := by
  rw [byStars]
  split
  next e h => exact ((classify_invalid ..).mpr h).symm
  next h =>
    rw [classify_valid ((validate_iff_validInput ..).mp h)]
    exact solve_eq _

end ThreePlane.Compute.Star
