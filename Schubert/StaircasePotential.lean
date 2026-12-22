module

public import Schubert.StaircaseEquiv

@[expose] public section

/-! # Integer potentials associated to one monotone path

The row potential is the sum of the positive differences between a
row and the successive path endpoints. The column potential sums the
endpoints strictly before the column. Their excess over the matrix
weight ir vanishes exactly along the path. A small additional term
cuts off rows below the start at column zero.
-/

noncomputable section
namespace Schubert.Staircase.Track
open Finset

variable {k m s : ℕ} (P : Track k m s) (j : Fin k)

def rowPower (r : Fin (k+m)) : ℕ :=
  ((P.node 0 j).val - r.val) + ∑ t : Fin s, (r.val - (P.node t.succ j).val)

def columnPower (i : Fin s) : ℕ :=
  ∑ t : Fin s, if t < i then (P.node t.succ j).val else 0

def exponent (i : Fin s) (r : Fin (k+m)) : ℕ :=
  P.rowPower j r + P.columnPower j i - i.val * r.val

private theorem weight (i : Fin s) (r : ℕ) :
    i.val * r = ∑ t : Fin s, if t < i then r else 0 := by
  rw [← sum_filter]
  have e : (univ.filter fun t => t < i) = Iio i := by ext; simp
  rw [e,sum_const,Fin.card_Iio,smul_eq_mul]

theorem power_eq (i : Fin s) (r : Fin (k+m)) :
    i.val * r.val + P.exponent j i r = P.rowPower j r + P.columnPower j i := by
  apply Nat.add_sub_of_le
  rw [weight,rowPower,columnPower,add_assoc,← sum_add_distrib]
  apply le_add_left
  apply sum_le_sum
  intro t _
  split <;> omega

theorem on_run (i : Fin s) (r : Fin (k+m)) :
    P.exponent j i r = 0 ↔ r ∈ P.run i j := by
  have h0 := P.power_eq j i r
  rw [run,mem_Icc]
  have eq : P.exponent j i r = 0 ↔ i.val * r.val =
      P.rowPower j r + P.columnPower j i := by omega
  rw [eq,weight,rowPower,columnPower,add_assoc,← sum_add_distrib]
  let g (t : Fin s) := if t < i then r.val else 0
  let f (t : Fin s) := r.val - (P.node t.succ j).val +
    (if t < i then (P.node t.succ j).val else 0)
  have le (t : Fin s) : g t ≤ f t := by unfold g f; split <;> omega
  constructor
  · intro h
    have e : (∑ t, g t) = (∑ t, f t) :=
      le_antisymm (sum_le_sum (fun t _ => le t)) ((Nat.le_add_left _ _).trans_eq h.symm)
    have each (t : Fin s) := (sum_eq_sum_iff_of_le (fun t _ => le t)).mp e t (mem_univ _)
    constructor
    · by_cases hi : i.val = 0
      · have start : i.castSucc = 0 := Fin.ext hi
        rw [start,Fin.le_def]
        change ∑ t, g t = (P.node 0 j).val - r.val + ∑ t, f t at h
        omega
      · let t : Fin s := ⟨i.val-1,by omega⟩
        have lt : t < i := Fin.lt_def.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.one_pos)
        have ht : t.succ = i.castSucc := Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi))
        have a := each t
        simp only [g,f,ite_eq_left lt,ht] at a
        omega
    · have a := each i
      simp only [g,f,lt_self_iff_false,ite_false] at a
      omega
  · rintro ⟨lo,hi⟩
    have start := (P.monotone j (Fin.zero_le i.castSucc)).trans lo
    rw [Nat.sub_eq_zero_of_le (Fin.le_def.mp start),zero_add]
    refine sum_congr rfl fun t _ => ?_
    by_cases lt : t < i
    · have hv := (P.monotone j (show t.succ ≤ i.castSucc from
        Fin.le_def.mpr (Fin.lt_def.mp lt))).trans lo
      rw [ite_eq_left lt,ite_eq_left lt,Nat.sub_add_cancel (Fin.le_def.mp hv)]
    · have hv := hi.trans (P.monotone j (show i.succ ≤ t.succ from
        Fin.succ_le_succ_iff.mpr (le_of_not_gt lt)))
      rw [ite_eq_right lt,ite_eq_right lt,Nat.sub_eq_zero_of_le (Fin.le_def.mp hv),zero_add]

end Schubert.Staircase.Track
