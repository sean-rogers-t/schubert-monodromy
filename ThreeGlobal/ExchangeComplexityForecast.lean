module

public import ThreeGlobal.ExchangeComplexityJoint

/-! Choose one proof-backed charge bound using the raw dimensions and flag count. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}
open ThreePlane.Exchange.Algorithm.Extension Trace

namespace Joint
open Adaptive (thin thin_le area)
open Route

def perJob (route : Route) (a N D : ℕ) := max ((D+1)*thin a N) (reserve route a N D)

variable (route : Route)

noncomputable def dp (k m : ℕ) (l : Partitions) :=
  match h : validate k m l with
  | some _ => 0
  | none => charge route ((validate_eq_none_iff ..).mp h).2 (Equiv.refl _)

noncomputable def priceOf (j : Job) :=
  match validate j.k j.m j.l with
  | some _ => 0
  | none =>
    if j.k = 2 then selected (rowWeights j.l)
    else if j.m = 2 then selected (colWeights j.l)
    else if (rowProbe j.k j.m j.l).isSome then 0
    else if (oppositeProbe j.k j.m j.l).isSome then 0
    else if j.m < j.k then dp route j.m j.k (Simplify.dual j.k j.m j.l)
    else dp route j.k j.m j.l

theorem dp_bound {l : Partitions} (hk : k ≤ a) (hn : k+m ≤ N) (hd : l.length ≤ D) :
    dp route k m l ≤ perJob route a N D := by
  rw [dp]
  split
  · exact Nat.zero_le _
  exact (charge_bound route _ (Equiv.refl _) hk hn hd).trans
    (le_max_right ..)

theorem price_bound {j : Job} (h : Within a N D j.k j.m j.l) :
    priceOf route j ≤ perJob route a N D := by
  obtain ⟨side,dim,len⟩ := h
  rw [priceOf]
  split
  · exact Nat.zero_le _
  next e =>
    have A := ((validate_iff_validInput ..).mp e).2
    have gaps := Adaptive.area j.l
    rw [A] at gaps
    have mono : (D+1) * thin a N ≤ perJob route a N D := le_max_left ..
    split
    next row =>
      apply le_trans _ mono
      apply thin_le (by simpa only [rowWeights,List.length_map] using len)
      exact gaps.1.trans (by rw [row]; split <;> omega)
    split
    next col =>
      apply le_trans _ mono
      apply thin_le (by simpa only [colWeights,List.length_map] using len)
      exact gaps.2.trans (by rw [col]; split <;> omega)
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    split
    · apply dp_bound route (by omega) (by omega)
      simpa only [Simplify.dual,Simplify.write,List.length_map,List.length_ofFn] using len
    exact dp_bound route (by omega) dim len

noncomputable def countJobs (k m : ℕ) (l : Partitions) :=
  ((main k m l).2.map (priceOf route)).sum

theorem rows_job {l : Partitions} (v : ValidInput 2 m l) :
    countJobs route 2 m l = selected (rowWeights l) := by
  have e := (validate_iff_validInput ..).mpr v
  simp [countJobs,main,small,e,priceOf]

theorem columns_job {l : Partitions} (v : ValidInput k 2 l) (ne : k ≠ 2) :
    countJobs route k 2 l = selected (colWeights l) := by
  have e := (validate_iff_validInput ..).mpr v
  simp [countJobs,main,small,e,ne,priceOf]

noncomputable def total (k m : ℕ) (l : List (List ℕ)) : ℕ :=
  if k = 2 ∨ m = 2 then
    match validate k m l with
    | some _ => 0
    | none =>
      let t := if k = 2 then rowWeights l else colWeights l
      Pivot.charge (t.filter (0 < ·))
  else countJobs route k m l

theorem total_jobs (k m : ℕ) (l : List (List ℕ)) :
    total route k m l ≤ countJobs route k m l := by
  rw [total]
  split
  next side =>
    split
    · exact Nat.zero_le _
    next e =>
      have v := (validate_iff_validInput ..).mp e
      dsimp only
      split
      next r => subst k; rw [rows_job route v]; exact Pivot.charge_le _
      next r =>
        obtain rfl := side.resolve_left r
        rw [columns_job route v r]
        exact Pivot.charge_le _
  exact le_rfl



def forecast (route : Route) (k m d : ℕ) :=
  Trace.depth k m d * perJob route (min k m) (k+m) d

theorem total_le (k m : ℕ) (l : Partitions) :
    total route k m l ≤ forecast route k m l.length := by
  have h := main_le k m l
  exact (total_jobs route ..).trans
    ((items_bound _ _ fun j hj => price_bound route (h.2 j hj)).trans
      (Nat.mul_le_mul_right _ h.1))

def choose (k m d : ℕ) : Route :=
  if forecast .shared k m d < forecast direct k m d then .shared else .direct

/-- Defer both forecasts until the first unresolved general-rank job.
All fallback jobs use the same raw dimensions, hence the same route. -/
@[noinline] def delayed (k m d u v : ℕ) (p : Partitions) :=
  Packed.fromPartitions (kernel (choose k m d)) u v p

def solve (k m : ℕ) (l : Partitions) :=
  Score.dispatch (delayed k m l.length) k m l

theorem solve_packed (k m : ℕ) (l : Partitions) :
    solve k m l = Packed.algorithm (kernel (choose k m l.length)) k m l := rfl

noncomputable def spent (k m : ℕ) (l : Partitions) := total (choose k m l.length) k m l

theorem solve_eq (k m : ℕ) (l : Partitions) : solve k m l = classify k m l :=
  (solve_packed ..).trans (Packed.algorithm_eq ..)

theorem spent_le (k m : ℕ) (l : Partitions) :
    spent k m l ≤ min (forecast direct k m l.length) (forecast .shared k m l.length) := by
  apply (total_le ..).trans
  rw [choose]
  split <;> omega

open ThreePlane.Bridge ThreePlane.Exchange.Wreath

theorem positive (K : Type) [Field K] [CharZero K]
    (k m : ℕ) (l : Partitions) (d : ℕ) (xs : List (ℕ × ℕ)) :
    solve k m l = .positive d xs ↔
      ValidInput k m l ∧ 0 < d ∧ genericDegree K (k+m) m (rows k l) = d ∧
      Tower (geometricAction K (k+m) m (rows k l)) xs ∧
      Tower (incidenceAction K (k+m) m (rows k l)) xs :=
  by rw [solve_packed,Packed.positive _ K]

end Joint
end ThreePlane.Compute.LR.Complexity
