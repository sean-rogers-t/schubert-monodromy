module

public import Schubert.BKPSurplus

/-! # Certifying a positive transition by its first and last box -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

open Local Finset

theorem loss_pos {x z y : Shape k m} {p : ℕ} {j i a : Fin k}
    (hj : j.val = 0) (box : Box x z j) (hy : Step p z y)
    (hi : i ∈ lastRows x y) (ha : a < i) (lt : y.val a < m) :
    0 < loss p x y := by
  have h : Ready p x y := front_ready (z:=z) (by simp [front,box.step,hy])
  rw [loss,Matrix.sub_apply,Matrix.add_apply,U_front,U_back,
    front_sum h (flagWeight x),back_sum h (flagWeight y)]
  have hw : 0 < ∑ u ∈ lastRows x y, flagWeight y u.val := by
    apply sum_pos' (fun l _ => by unfold flagWeight; split <;> omega)
    refine ⟨i,hi,?_⟩
    rw [flagWeight,ite_eq_left (by exact ⟨a,by omega,lt⟩)]
    omega
  have hz : flagWeight x j.val = 0 := by
    unfold flagWeight
    split
    next e =>
      obtain ⟨r,e,_⟩ := e
      omega
    rfl
  suffices g : ∑ u ∈ firstRows x y, flagWeight x u.val ≤ E p x y by omega
  by_cases hor : ∀ r l, r < l → y.val l ≤ x.val r
  · have st : Step (p+1) x y := ⟨h.1,hor,h.2⟩
    have mem : j ∈ rows x y := mem_filter.mpr ⟨mem_univ _,
      lt_of_lt_of_le (by rw [box.inc]; omega) (hy.1 j)⟩
    rw [(horizontal_rows hor).1,E,Matrix.of_apply,ite_eq_left st,← add_sum_erase _ _ mem,hz,zero_add]
    have e := sum_le_sum (s:=(rows x y).erase j) (f:=fun l => flagWeight x l.val)
      (g:=fun _ => (1:ℤ)) (fun l _ => by unfold flagWeight; split <;> omega)
    rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem mem] at e
    have := card_pos.mpr (show (rows x y).Nonempty from ⟨j,mem⟩)
    omega
  have no : ¬Step (p+1) x y := fun u => hor u.2.1
  rw [E,Matrix.of_apply,ite_eq_right no]
  refine le_of_eq (sum_eq_zero ?_)
  intro l hl
  push Not at hor
  obtain ⟨r,t,rt,bad⟩ := hor
  have force (u : Fin k) (h : y.val t ≤ x.val r + delta r u) : r = u := by
    by_contra ne
    rw [delta_of_ne ne] at h
    omega
  have h1 := force l ((mem_first.mp hl).2 r t rt)
  have h2 := force j (by rw [← box r]; exact hy.2.1 r t rt)
  rwa [← h1,h2]

end Schubert.KP
