module

public import ThreeGlobal.ExchangeComplexityAdaptive

/-!
# Account for thin terminal jobs by area

All surviving gaps consume cells. At two rows their sum is at most
twice the width, regardless of the number of labels, and similarly
for two columns. This avoids a spurious quadratic dependence on labels.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}

open ThreePlane.Exchange.Algorithm.Extension Trace
namespace Adaptive

private theorem ones (u : List ℕ) : u.count 1 ≤ u.sum := by
  induction u with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons,List.sum_cons]
    split
    next e => rw [beq_iff_eq.mp e]; omega
    omega

theorem area (l : Partitions) :
    (rowWeights l).sum ≤ (l.map List.sum).sum ∧
    (colWeights l).sum ≤ (l.map List.sum).sum := by
  unfold rowWeights colWeights
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact ⟨Nat.add_le_add (by cases u <;> simp; omega) ih.1,
      Nat.add_le_add (ones u) ih.2⟩

private theorem sum_filter (l : List ℕ) : (l.filter (0 < ·)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

/-- Small sides contribute no height-dependent overhead when the area vanishes. -/
def thin (a N : ℕ) := 2 * ((if a = 0 then 0 else N)/2+1)

theorem thin_le {l : List ℕ} (len : l.length ≤ D)
    (cells : l.sum ≤ 2*(if a = 0 then 0 else N)) :
    selected l ≤ (D+1)*thin a N := by
  let u := l.filter (0 < ·)
  have h := (List.length_filter_le (p := (0 < ·)) (l := l)).trans len
  have w : u.sum ≤ 2*(if a = 0 then 0 else N) := le_trans (le_of_eq (sum_filter l)) cells
  apply (Plan.simultaneous u).1.trans
  rw [thin,← Nat.mul_assoc]
  exact Nat.mul_le_mul (by unfold u; omega) ((min_le_right ..).trans (by omega))

def perJob (a N : ℕ) := max (thin a N) (work a N)

noncomputable def dp (k m : ℕ) (l : Partitions) :=
  match h : validate k m l with
  | some _ => 0
  | none => charge ((validate_eq_none_iff ..).mp h).2 (Equiv.refl _)

noncomputable def priceOf (j : Job) :=
  match validate j.k j.m j.l with
  | some _ => 0
  | none =>
    if j.k = 2 then selected (rowWeights j.l)
    else if j.m = 2 then selected (colWeights j.l)
    else if (rowProbe j.k j.m j.l).isSome then 0
    else if (oppositeProbe j.k j.m j.l).isSome then 0
    else if j.m < j.k then dp j.m j.k (Simplify.dual j.k j.m j.l)
    else dp j.k j.m j.l

theorem dp_bound {l : Partitions} (hk : k ≤ a) (hn : k+m ≤ N) (hd : l.length ≤ D) :
    dp k m l ≤ (D+1) * perJob a N := by
  rw [dp]
  split
  · exact Nat.zero_le _
  exact (charge_le _ (Equiv.refl _) hk hn hd).trans
    (Nat.mul_le_mul (Nat.le_succ _) (le_max_right ..))

theorem price_bound {j : Job} (h : Within a N D j.k j.m j.l) :
    priceOf j ≤ (D+1) * perJob a N := by
  obtain ⟨side,dim,len⟩ := h
  rw [priceOf]
  split
  · exact Nat.zero_le _
  next e =>
    have A := ((validate_iff_validInput ..).mp e).2
    have gaps := area j.l
    rw [A] at gaps
    have mono := Nat.mul_le_mul_left (D+1) (show thin a N ≤ perJob a N from le_max_left ..)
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
    · apply dp_bound (by omega) (by omega)
      simpa only [Simplify.dual,Simplify.write,List.length_map,List.length_ofFn] using len
    exact dp_bound (by omega) dim len

noncomputable def countJobs (k m : ℕ) (l : Partitions) :=
  ((main k m l).2.map priceOf).sum

theorem rows_job {l : Partitions} (v : ValidInput 2 m l) :
    countJobs 2 m l = selected (rowWeights l) := by
  have e := (validate_iff_validInput ..).mpr v
  simp [countJobs,main,small,e,priceOf]

theorem columns_job {l : Partitions} (v : ValidInput k 2 l) (ne : k ≠ 2) :
    countJobs k 2 l = selected (colWeights l) := by
  have e := (validate_iff_validInput ..).mpr v
  simp [countJobs,main,small,e,ne,priceOf]

noncomputable def total (k m : ℕ) (l : List (List ℕ)) : ℕ :=
  if k = 2 ∨ m = 2 then
    match validate k m l with
    | some _ => 0
    | none =>
      let t := if k = 2 then rowWeights l else colWeights l
      Pivot.charge (t.filter (0 < ·))
  else countJobs k m l

theorem total_jobs (k m : ℕ) (l : List (List ℕ)) :
    total k m l ≤ countJobs k m l := by
  rw [total]
  split
  next side =>
    split
    · exact Nat.zero_le _
    next e =>
      have v := (validate_iff_validInput ..).mp e
      dsimp only
      split
      next r => subst k; rw [rows_job v]; exact Pivot.charge_le _
      next r =>
        obtain rfl := side.resolve_left r
        rw [columns_job v r]
        exact Pivot.charge_le _
  exact le_rfl


/-- The ambient and short-side coefficient is independent of the label count. -/
def factor (a N : ℕ) := (a/2+1) * perJob a N

theorem linear (k m : ℕ) (l : Partitions) :
    total k m l ≤ (l.length+1) * factor (min k m) (k+m) := by
  have h := main_le k m l
  have depth : (main k m l).2.length ≤ min k m / 2 + 1 :=
    h.1.trans (Nat.add_le_add_right (min_le_left ..) _)
  apply (total_jobs ..).trans
  apply (items_bound _ priceOf (fun j hj => price_bound (h.2 j hj))).trans
  exact (Nat.mul_le_mul_right _ depth).trans_eq (by rw [factor]; ring)

theorem algorithm (k m : ℕ) (l : Partitions) :
    Score.Dyadic.algorithm k m l = classify k m l ∧
    total k m l ≤ (l.length+1) * factor (min k m) (k+m) :=
  ⟨Score.Dyadic.algorithm_eq ..,linear ..⟩

end Adaptive
end ThreePlane.Compute.LR.Complexity
