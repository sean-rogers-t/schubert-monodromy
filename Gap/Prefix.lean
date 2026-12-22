module

public import Schubert.BKPStrict

/-! # Strict prefix bounds with a movable cutoff -/

@[expose] public section
noncomputable section
namespace Schubert.KP.Gap
open Presentation Local Finset Room
open scoped Classical

variable {k m s p : ℕ} {x y w z : Shape k m} {i : Fin k}


def Area (x : Shape k m) (a : Fin s → ℕ) : Prop :=
  (∑ j, x.val j) + (∑ l, a l) + 1 = k*m

/-- The first r rows must fit before the last k−r strips, up to a cutoff.
With cutoff k−1 these are strict dominance inequalities for the complement. -/
def Prefix (x : Shape k m) (a : Fin s → ℕ) (bound : ℕ) : Prop :=
  ∀ t : ℕ, k-t ≤ bound → load (gap x) (k-t) ≤ load a (s-t)

/-- Space remaining after inserting the strip, relative to the previous shape. -/
def Fits (x y : Shape k m) (j : Fin k) : Prop :=
  lastGap x j.val < gap y j

/-- The greedy first strip puts all its boxes as high as possible. -/
def First (x y : Shape k m) : Prop :=
  ∀ i, Fits x y i → ∀ j, i < j → y.val j = x.val j

variable {a : Fin (s+1) → ℕ} {d : ℕ}

theorem area_next (ar : Area x a) (st : Step (a 0) x y) :
    Area y (fun i : Fin s => a i.succ) := by
  unfold Area at *
  rw [Fin.sum_univ_succ] at ar
  rw [st.2.2]
  dsimp only
  omega

theorem prefix_lt {b : Fin s → ℕ} (ar : Area x b) (pr : Prefix x b d) : d < k := by
  by_contra! le
  have h := pr 0 (by omega)
  rw [Nat.sub_zero,Nat.sub_zero,load_all b] at h
  have e := gap_total x
  unfold Area at ar
  omega

theorem gap_step (st : Step p x y) (j : Fin k) :
    lastGap x j.val ≤ gap y j :=
  lastGap_le (fun i l hil => Nat.sub_le_sub_left (st.2.1 i l hil) m) j

theorem saturated {r : ℕ} (st : Step p x y)
    (sat : ∀ j : Fin k, j.val < r → ¬ Fits x y j) (hr : r ≤ k) :
    load (gap y) r = load (gap x) (r-1) := by
  induction r with
  | zero => simp [load_zero]
  | succ r ih =>
    let j : Fin k := ⟨r,hr⟩
    have e : gap y j = lastGap x j.val :=
      le_antisymm (le_of_not_gt (sat j (by simp [j]))) (gap_step st j)
    rw [load_step (gap y) j,e]
    change load (gap y) r + lastGap x r = load (gap x) r
    rw [ih (fun l h => sat l (by omega)) (by omega)]
    exact (lastGap_add x (by omega)).symm

theorem shift_load (ha : Monotone a) (pr : Prefix x a d) (t : ℕ) (ht : k-t-1 ≤ d) :
    load (gap x) (k-t-1) ≤ load (fun i : Fin s => a i.succ) (s-t) := by
  have e := pr (t+1) (by omega)
  rw [show k-(t+1) = k-t-1 by omega,show s+1-(t+1) = s-t by omega] at e
  exact e.trans (load_shift a ha (Nat.sub_le _ _))

theorem shift_prefix (st : Step (a 0) x y) (ha : Monotone a) (pr : Prefix x a d)
    {r : ℕ} (hr : r ≤ d+1) (sat : ∀ j : Fin k, j.val < r → ¬ Fits x y j) :
    Prefix y (fun i : Fin s => a i.succ) r := by
  intro t ht
  rw [saturated st (fun l h => sat l (by omega)) (Nat.sub_le k t)]
  exact shift_load ha pr t (by omega)

theorem first_prefix (st : Step (a 0) x y) (ha : Monotone a) (pr : Prefix x a d)
    (gr : First x y) : Prefix y (fun i : Fin s => a i.succ) d := by
  intro t ht
  by_cases ho : ∃ l : Fin k, l.val < k-t ∧ Fits x y l
  · obtain ⟨l,hl,fit⟩ := ho
    have eq : load (gap y) (k-t) + ∑ i, y.val i =
        load (gap x) (k-t) + ∑ i, x.val i := by
      rw [load,load,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      split
      · exact (Nat.sub_add_cancel (y.property.2 j)).trans
          (Nat.sub_add_cancel (x.property.2 j)).symm
      next h =>
        rw [gr l fit j (by omega)]
    have e := pr t ht
    have le : load a (s+1-t) ≤ a 0 + load (fun i : Fin s => a i.succ) (s-t) := by
      by_cases h : t ≤ s
      · rw [show s+1-t = (s-t)+1 by omega,load_tail]
      rw [show s+1-t = 0 by omega,load_zero]
      exact Nat.zero_le _
    have := st.2.2
    omega
  push Not at ho
  rw [saturated st ho (Nat.sub_le k t)]
  exact shift_load ha pr t (by omega)

/-- There is at most one strip which never bypasses available space. -/
theorem first_unique (hy : Step p x y) (hz : Step p x z)
    (gy : First x y) (gz : First x z) : y = z := by
  suffices h : ∀ l, y.val l ≤ z.val l by
    exact Subtype.ext (funext fun j => (sum_eq_sum_iff_of_le (fun l _ => h l)).mp
      (hy.2.2.trans hz.2.2.symm) j (mem_univ _))
  intro l
  by_contra! bad
  have other : ∃ j, y.val j < z.val j := by
    by_contra! le
    have e := (sum_eq_sum_iff_of_le (s:=univ) (fun a _ => le a)).mp
      (hz.2.2.trans hy.2.2.symm) l (mem_univ _)
    omega
  obtain ⟨j,hj⟩ := other
  rcases lt_trichotomy l j with h|h|h
  · have f : Fits x z l := by
      have := gap_step hy l
      have := y.property.2 l
      unfold Fits gap at *
      omega
    have := gz l f j h
    have := hy.1 j
    omega
  · subst j
    omega
  · have f : Fits x y j := by
      have := gap_step hz j
      have := z.property.2 j
      unfold Fits gap at *
      omega
    have := gy j f l h
    have := hz.1 l
    omega

theorem first_or_later (st : Step p x y)
    (ear : ∀ l : Fin k, l < i → ¬ Fits x y l) :
    First x y ∨ ∃ j, i < j ∧ x.val j < y.val j := by
  by_cases e : First x y
  · exact Or.inl e
  unfold First at e
  push Not at e
  obtain ⟨l,fl,j,hj,ne⟩ := e
  have il : i ≤ l := le_of_not_gt (fun h => ear _ h fl)
  exact .inr ⟨j,il.trans_lt hj,lt_of_le_of_ne (st.1 j) (Ne.symm ne)⟩

end Schubert.KP.Gap
