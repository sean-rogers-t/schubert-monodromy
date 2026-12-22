module

public import Gap.Prefix

/-! # A distinguished box and the two possible rows after transport -/

@[expose] public section
noncomputable section
namespace Schubert.KP.Gap
open Presentation Local Finset Room
open scoped Classical

variable {k m s p : ℕ} {x y w z : Shape k m} {i : Fin k}


theorem fits_iff : Fits x y i ↔ y.val i < m ∧ ∀ l, l < i → y.val i < x.val l := by
  constructor
  · intro f
    have h := y.property.2 i
    unfold Fits gap at f
    refine ⟨by omega,fun l lt => ?_⟩
    have e := gap_le_lastGap x lt
    unfold gap at e
    omega
  rintro ⟨h,h'⟩
  unfold Fits lastGap
  split
  next e =>
    have t := h' ⟨i.val-1,by omega⟩ (by show i.val-1 < i.val; omega)
    unfold gap
    omega
  unfold gap
  omega

theorem add_box (st : Step p x y) (fit : Fits x y i) :
    ∃ z : Shape k m, Box y z i ∧ Step (p+1) x z := by
  obtain ⟨hi,ha⟩ := fits_iff.mp fit
  let f (j) := y.val j + delta j i
  have le (a b) (lt : a < b) : f b ≤ x.val a := by
    by_cases t : b = i
    · subst b
      simpa only [f,delta_self] using Nat.succ_le_of_lt (ha a lt)
    simpa [f,delta_of_ne t] using st.2.1 a b lt
  have anti : Antitone f := by
    intro a b h
    rcases h.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (le a b lt).trans ((st.1 a).trans (Nat.le_add_right _ _))
  have cap : ∀ j, f j ≤ m := by
    intro j
    by_cases e : j = i
    · subst j
      simpa only [f,delta_self] using Nat.succ_le_of_lt hi
    simpa [f,delta_of_ne e] using y.property.2 j
  let z : Shape k m := ⟨f,anti,cap⟩
  have b : Box y z i := fun _ => rfl
  refine ⟨z,b,fun j => (st.1 j).trans (b.step.1 j),le,?_⟩
  rw [b.step.2.2,st.2.2,Nat.add_assoc]

/-- At most one ordinary step is reserved per output z. Either the
distinguished box stays in row i with no growth below it, or it goes
to i+1, in which case that row must grow. -/
def Reserve (p : ℕ) (x w : Shape k m) (i : Fin k) (y z : Shape k m) : Prop :=
  Step p w z ∧ ((Box y z i ∧ ∀ j, i < j → z.val j = x.val j) ∨
    ∃ j : Fin k, j.val = i.val+1 ∧ Box y z j ∧ x.val j < z.val j)

theorem reserve_unique (p : ℕ) (x w : Shape k m) (i : Fin k) (y y' z : Shape k m)
    (h : Reserve p x w i y z) (h' : Reserve p x w i y' z) : y = y' := by
  rcases h.2 with ⟨b,s⟩ | ⟨j,e,b,u⟩ <;> rcases h'.2 with ⟨b',s'⟩ | ⟨l,f,b',v⟩
  · exact b.left_unique b'
  · exact False.elim (v.ne (s l (by omega)).symm)
  · exact False.elim (u.ne (s' j (by omega)).symm)
  · obtain rfl : l = j := Fin.ext (f.trans e.symm)
    exact b.left_unique b'

theorem same_row (st : Step p x y) (bx : Box x w i) {l : Fin k}
    (hl : l ≤ i) (fit : Fits x y l) (gr : First x y) :
    ∃ z, Box y z i ∧ Reserve p x w i y z := by
  have f : Fits x y i := by
    rcases hl.eq_or_lt with rfl|lt
    · exact fit
    have e := gr l fit i lt
    rw [fits_iff,e]
    have := bx.inc
    exact ⟨by have := w.property.2 i; omega,fun j h => by have := bx.step.2.1 j i h; omega⟩
  obtain ⟨z,bz,hz⟩ := add_box st f
  have b := bx.step
  have a : Step p w z := by
    refine ⟨fun j => ?_,fun j u h => (hz.2.1 j u h).trans (b.1 j),?_⟩
    · rw [bx j,bz j]
      exact Nat.add_le_add_right (st.1 j) _
    have := hz.2.2
    have := b.2.2
    omega
  refine ⟨z,bz,a,Or.inl ⟨bz,fun j h => ?_⟩⟩
  rw [bz.same h.ne',gr l fit j (hl.trans_lt h)]

theorem next_row (st : Step p x y) (bx : Box x w i) (sat : ¬ Fits x y i)
    {j : Fin k} (e : j.val = i.val+1) :
    ∃ z, Box y z j ∧ Reserve p x w i y z := by
  have gt : x.val i < y.val i := by
    by_contra! le
    apply sat
    rw [fits_iff]
    have := bx.inc
    exact ⟨by have := w.property.2 i; omega,fun l h => by have := bx.step.2.1 l i h; omega⟩
  have ij : i < j := by omega
  have f : Fits y y j := by
    have h := (st.2.1 i j ij).trans_lt gt
    exact fits_iff.mpr ⟨h.trans_le (y.property.2 i),
      fun l hl => h.trans_le (y.property.1 (show l ≤ i by omega))⟩
  have zy : Step 0 y y := ⟨fun _ => le_rfl,fun _ _ h => y.property.1 h.le, by simp⟩
  obtain ⟨z,bz,hz⟩ := add_box zy f
  have b := bx.step
  have a : Step p w z := by
    refine ⟨fun l => ?_,fun l r h => ?_,?_⟩
    · by_cases t : l = i
      · subst l
        rw [bx.inc]
        exact (Nat.succ_le_of_lt gt).trans (hz.1 _)
      rw [bx.same t]
      exact (st.1 l).trans (hz.1 l)
    · by_cases t : r = j
      · subst r
        rw [bz.inc]
        have q := st.2.1 i j ij
        have a := bx.inc
        have d := w.property.1 (show l ≤ i by omega)
        omega
      rw [bz.same t]
      exact (st.2.1 l r h).trans (b.1 l)
    have := st.2.2
    have := b.2.2
    have := bz.step.2.2
    omega
  exact ⟨z,bz,a,Or.inr ⟨j,e,bz,by have := bz.inc; have := st.1 j; omega⟩⟩

end Schubert.KP.Gap
