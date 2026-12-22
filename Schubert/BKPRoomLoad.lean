module

public import Schubert.BKPLoad

/-!
# Prefix sums for rectangle filling

The last gap in a prefix bounds the number of boxes that can be
placed in its rows in one step. In the reverse direction interlacing
ensures that the old gaps fit into the new gaps one row lower.
-/

@[expose] public section

noncomputable section
namespace Schubert.KP.Room
open Presentation Finset
open scoped Classical

variable {k m s p : ℕ} {x y : Shape k m}

theorem load_zero (a : Fin s → ℕ) : load a 0 = 0 := by simp [load]

theorem load_all (a : Fin s → ℕ) : load a s = ∑ i, a i := by
  simp [load]

theorem load_step (a : Fin s → ℕ) (i : Fin s) :
    load a (i.val+1) = load a i.val + a i := by
  have e (j : Fin s) : (if j.val < i.val+1 then a j else 0) =
      (if j.val < i.val then a j else 0) + (if i = j then a j else 0) := by
    split_ifs <;> omega
  simp only [load,e,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

theorem load_tail (a : Fin (s+1) → ℕ) (r : ℕ) :
    load a (r+1) = a 0 + load (fun i : Fin s => a i.succ) r := by
  rw [load,Fin.sum_univ_succ]
  simp [load]

theorem load_shift (a : Fin (s+1) → ℕ) (ha : Monotone a) {r : ℕ} (hr : r ≤ s) :
    load a r ≤ load (fun i : Fin s => a i.succ) r := by
  rw [load,Fin.sum_univ_castSucc,load]
  simp only [Fin.val_last,Fin.val_castSucc,ite_eq_right (not_lt.mpr hr),add_zero]
  apply sum_le_sum
  intro i _
  split
  · exact ha Fin.castSucc_lt_succ.le
  exact le_rfl

def gap (x : Shape k m) (i : Fin k) : ℕ := m - x.val i

theorem gap_total (x : Shape k m) : load (gap x) k + (∑ i, x.val i) = k*m := by
  rw [load_all,← sum_add_distrib]
  simp [gap,Nat.sub_add_cancel (x.property.2 _)]

/-- The final gap among the first r rows, or zero for the empty prefix. -/
def lastGap (x : Shape k m) (r : ℕ) : ℕ :=
  if h : 0 < r ∧ r ≤ k then gap x ⟨r-1,by omega⟩ else 0

theorem lastGap_zero (x : Shape k m) : lastGap x 0 = 0 := by simp [lastGap]

theorem lastGap_step (x : Shape k m) (i : Fin k) :
    lastGap x (i.val+1) = gap x i := by
  simp [lastGap,show i.val+1 ≤ k by omega]

theorem lastGap_add (x : Shape k m) {r : ℕ} (hr : r ≤ k) :
    load (gap x) r = load (gap x) (r-1) + lastGap x r := by
  cases r with
  | zero => simp [lastGap_zero]
  | succ r =>
    let i : Fin k := ⟨r,by omega⟩
    exact (load_step (gap x) i).trans (congrArg (load (gap x) i.val + ·) (lastGap_step x i).symm)

theorem gap_le_lastGap (x : Shape k m) {i j : Fin k} (h : i < j) :
    gap x i ≤ lastGap x j.val := by
  have hj : 0 < j.val ∧ j.val ≤ k := by omega
  rw [lastGap,dite_eq_left hj]
  exact Nat.sub_le_sub_left (x.property.1 (by change i.val ≤ j.val-1; omega)) m

theorem lastGap_le {f : Fin k → ℕ} (h : ∀ i j, i < j → gap x i ≤ f j) (j : Fin k) :
    lastGap x j.val ≤ f j := by
  unfold lastGap
  split
  · exact h _ j (by change j.val-1 < j.val; omega)
  exact Nat.zero_le _

theorem lastGap_le_gap (x : Shape k m) (j : Fin k) : lastGap x j.val ≤ gap x j :=
  lastGap_le (fun _ _ h => Nat.sub_le_sub_left (x.property.1 h.le) m) j

private theorem gap_le_next (h : Step p x y) {r : ℕ} (hr : r ≤ k) :
    load (gap x) (r-1) ≤ load (gap y) r := by
  induction r with
  | zero => simp [load_zero]
  | succ r ih =>
    let j : Fin k := ⟨r,by omega⟩
    have le : lastGap x r ≤ gap y j :=
      lastGap_le (fun i l hil => Nat.sub_le_sub_left (h.2.1 i l hil) m) j
    have l : r ≤ k := by omega
    rw [Nat.add_sub_cancel,lastGap_add x l]
    exact (Nat.add_le_add (ih l) le).trans_eq (load_step (gap y) j).symm

private theorem gap_le_step (h : Step p x y) (r : ℕ) :
    load (gap x) r ≤ p + load (gap y) r := by
  let d (i : Fin k) := y.val i - x.val i
  have hd : ∑ i, d i = p := by
    have eq : ∑ i, (d i + x.val i) = ∑ i, y.val i :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (h.1 i)
    rw [sum_add_distrib] at eq
    have := h.2.2
    omega
  rw [← hd,load,load,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have := h.1 i
  have := y.property.2 i
  unfold d gap
  split <;> omega

theorem before {a : Fin (s+1) → ℕ} (st : Step (a 0) x y)
    (h : Room y (fun i : Fin s => a i.succ)) : Room x a := by
  refine ⟨?_,fun t => ?_⟩
  · rw [Fin.sum_univ_succ]
    have hh := h.1
    rw [st.2.2] at hh
    simpa only [add_assoc,add_comm,add_left_comm] using hh
  change load (gap x) (k-t) ≤ _
  by_cases ht : t ≤ s
  · rw [show s+1-t = s-t+1 by omega,load_tail]
    exact (gap_le_step st _).trans (Nat.add_le_add_left (h.2 t) _)
  have l := gap_le_next st (Nat.sub_le k (t-1))
  rw [show k-(t-1)-1 = k-t by omega] at l
  have e := h.2 (t-1)
  rw [show s-(t-1) = 0 by omega,load_zero] at e
  rw [show s+1-t = 0 by omega,load_zero]
  exact l.trans e

end Schubert.KP.Room
