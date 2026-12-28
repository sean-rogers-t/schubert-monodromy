module

public import ThreeGlobal.ExchangeLROrientCost

/-!
# Count the LR work of the public dispatcher

A terminal request incurs a two-row charge, a shorter-side charge
or zero if the answer is settled without these methods. We include
each request that can run, even if an outer layer subsequently falls
back to an earlier rectangle.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Trace

open ThreePlane.Exchange ThreePlane.Exchange.Algorithm.Extension

def selected (l : List ℕ) := Plan.charge (l.filter (0 < ·))

/-- A value returned by rowProbe on a rectangle with neither side
two needs no call to the LR solver. -/
noncomputable def price (j : Job) :=
  match validate j.k j.m j.l with
  | some _ => 0
  | none =>
    if j.k = 2 then selected (rowWeights j.l)
    else if j.m = 2 then selected (colWeights j.l)
    else if (rowProbe j.k j.m j.l).isSome then 0
    else if (oppositeProbe j.k j.m j.l).isSome then 0
    else orientCharge j.k j.m j.l

def flat (N d : ℕ) := (2*d+1) * (d*N / 4 + 1)

def perCall (a N d : ℕ) := flat N d + Fast.Cost.envelope a N d

private theorem sum_filter (l : List ℕ) : (l.filter (0 < ·)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

theorem selected_le {l : List ℕ} {N d : ℕ} (len : l.length ≤ d) (sum : l.sum ≤ d*N) :
    selected l ≤ flat N d := by
  let t := l.filter (0 < ·)
  have h : t.length ≤ d := (List.length_filter_le ..).trans len
  have w : t.sum ≤ d*N := le_trans (le_of_eq (sum_filter l)) sum
  exact (Plan.simultaneous t).1.trans (Nat.mul_le_mul (by omega)
    ((min_le_right ..).trans (by omega)))

theorem price_le {a N d : ℕ} {j : Job} (h : Within a N d j.k j.m j.l) :
    price j ≤ perCall a N d := by
  have dim := h.dim
  have len := h.flags
  rw [price,perCall]
  split
  · exact Nat.zero_le _
  next e =>
    have gaps := Shrink.gaps_sum ((validate_iff_validInput ..).mp e)
    split
    · exact (selected_le (by simpa only [rowWeights,List.length_map] using len)
        (gaps.1.trans (Nat.mul_le_mul len (show j.m ≤ N by omega)))).trans
        (Nat.le_add_right ..)
    split
    · exact (selected_le (by simpa only [colWeights,List.length_map] using len)
        (gaps.2.trans (Nat.mul_le_mul len (show j.k ≤ N by omega)))).trans
        (Nat.le_add_right ..)
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    exact ((orientCharge_le ..).trans (Fast.Cost.polynomial_le h.side dim len)).trans
      (Nat.le_add_left ..)

noncomputable def charge (k m : ℕ) (l : Partitions) : ℕ :=
  ((main k m l).2.map price).sum

def bound (k m d : ℕ) : ℕ :=
  depth k m d * perCall (min k m) (k+m) d

theorem charge_le (k m : ℕ) (l : Partitions) :
    charge k m l ≤ bound k m l.length := by
  have lim := main_le k m l
  exact (Fast.Cost.items_bound _ _ (fun j hj => price_le (lim.2 j hj))).trans
    (Nat.mul_le_mul_right _ lim.1)

theorem rows {m : ℕ} {l : Partitions} (v : ValidInput 2 m l) :
    charge 2 m l = selected (rowWeights l) := by
  have e := (validate_iff_validInput ..).mpr v
  simp [charge,main,small,e,price]

theorem columns {k : ℕ} {l : Partitions} (v : ValidInput k 2 l) (ne : k ≠ 2) :
    charge k 2 l = selected (colWeights l) := by
  have e := (validate_iff_validInput ..).mpr v
  simp [charge,main,small,e,ne,price]

end ThreePlane.Compute.LR.Trace
