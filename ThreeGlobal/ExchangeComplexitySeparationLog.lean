module

public import ThreeGlobal.ExchangeComplexitySeparationRaw
public import ThreeGlobal.ExchangeComplexitySeparationReads

/-!
# Record right bucket requests at precisely the tested centers

Use the two original dimension checks before calling the counted fold.
Record the result of that same fold in the test log.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm

abbrev Log := List (ℤ × ℕ)

variable {A ι : Type} {n d : ℕ}

def logging (f : ℤ → ℕ × Option A) (top : ℤ) : ℕ → Log × Option A
  | 0 => ([],none)
  | len+1 =>
    let hit := f top
    let entry := (top,hit.1)
    match hit.2 with
    | some a => ([entry],some a)
    | none =>
      let tail := logging f (top-1) len
      (entry :: tail.1,tail.2)

theorem logging_eq (f : ℤ → ℕ × Option A) (top : ℤ) (len : ℕ) :
    let v := scan (fun x => (f x).2) top len
    logging f top len = (v.1.map (fun x => (x,(f x).1)),v.2) := by
  induction len generalizing top with
  | zero => rfl
  | succ len ih =>
    dsimp only
    rw [logging,scan]
    dsimp only
    cases (f top).2 with
    | some _ => rfl
    | none =>
      dsimp only
      rw [ih]
      rfl

variable [DecidableEq ι] (kernel : Packed.Kernel) (e : Fin d ≃ ι)

def measured (r : VectorZ ι n) (a : ℤ) : ℕ × Option (VectorZ ι n) :=
  if Joint.Fast.meetMin r none ≤ a ∧ a ≤ r none - 2 then
    let T := DP.meetings r
    if T.first.center a ∧ T.second.center a then
      let hit := counted kernel (T.offered a) (DP.labels e) (T.total a)
      (hit.2,hit.1.map (T.emit a))
    else (0,none)
  else (0,none)

theorem measured_snd (r : VectorZ ι n) (a : ℤ) :
    (measured kernel e r a).2 = probe kernel e r a := by
  rw [measured,probe,Packed.select]
  dsimp only
  split_ifs <;> simp only [counted_eq]

theorem measured_fst {r : VectorZ ι n} {a : ℤ}
    (outer : Joint.Fast.meetMin r none ≤ a ∧ a ≤ r none - 2)
    (inner : (DP.meetings r).first.center a ∧ (DP.meetings r).second.center a) :
    (measured kernel e r a).1 = scans ((DP.meetings r).offered a) (DP.labels e) := by
  simp only [measured,ite_eq_left outer,ite_eq_left inner,counted_eq]

def recorded (r : VectorZ ι n) :=
  logging (measured kernel e r) (r none - 2) (r none - 2 - Joint.Fast.meetMin r none + 1).toNat

theorem recorded_eq (r : VectorZ ι n) :
    recorded kernel e r =
      ((search kernel e r).1.map (fun x => (x,(measured kernel e r x).1)),
        (search kernel e r).2) := by
  simp only [recorded,logging_eq,measured_snd,search]

theorem recorded_snd (r : VectorZ ι n) :
    (recorded kernel e r).2 =
      Packed.seek kernel (DP.meetings r) e (Joint.Fast.meetMin r none, r none - 2) := by
  rw [recorded_eq]
  exact search_snd kernel e r

end ThreePlane.Compute.LR.Separation
