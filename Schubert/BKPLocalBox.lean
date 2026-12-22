module

public import Schubert.BKPCore

@[expose] public section

/-! # A single box and two possible orders of a Pieri step

For an intermediate shape `z`, the single box can be placed first
(`front`) or last (`back`). In either case the intermediate shape is
determined by the row of the single box. The two filters `firstRows`
and `lastRows` express which choices are possible, purely in terms of
the endpoints.
-/

noncomputable section
namespace Schubert.KP.Local
open Presentation Finset
open scoped Classical

variable {k m p : ℕ} {x y z : Shape k m} {i j : Fin k}

def delta (a i : Fin k) : ℕ := if a = i then 1 else 0

@[simp] theorem delta_self (i : Fin k) : delta i i = 1 := by simp [delta]
theorem delta_of_ne (h : i ≠ j) : delta i j = 0 := by simp [delta,h]

def Box (x y : Shape k m) (i : Fin k) : Prop :=
  ∀ a, y.val a = x.val a + delta a i

def wt (x y : Shape k m) : ℤ := ∑ i ∈ rows x y, (i.val : ℤ)

theorem Box.inc (h : Box x y i) : y.val i = x.val i + 1 := by
  rw [h i,delta_self]

theorem Box.same (h : Box x y i) (ne : j ≠ i) : y.val j = x.val j := by
  rw [h j,delta_of_ne ne,add_zero]

theorem Box.weight (h : Box x y i) : wt x y = (i.val : ℤ) := by
  have e : rows x y = {i} := by
    ext a
    by_cases e : a = i <;> simp [rows,h a,delta,e,h.inc]
  simp [wt,e]

theorem Box.row_unique (h : Box x y i) (g : Box x y j) : i = j := by
  by_contra ne
  have := h.inc
  rw [g.same ne] at this
  omega

theorem Box.right_unique (h : Box x y i) (g : Box x z i) : y = z :=
  Subtype.ext (funext fun a => (h a).trans (g a).symm)

theorem Box.left_unique (h : Box x z i) (g : Box y z i) : x = y := by
  apply Subtype.ext
  funext a
  exact Nat.add_right_cancel ((h a).symm.trans (g a))

theorem Box.step (h : Box x y i) : Step 1 x y := by
  refine ⟨fun a => by rw [h a]; exact Nat.le_add_right _ _,?_,?_⟩
  · intro a b hab
    by_cases he : a = i
    · rw [h.same (ne_of_gt (he ▸ hab))]
      exact x.property.1 hab.le
    rw [← h.same he]
    exact y.property.1 hab.le
  rw [show y.val = fun a => x.val a + delta a i from funext h]
  simp [sum_add_distrib,delta]

theorem box_of_step (h : Step 1 x y) : ∃ i, Box x y i := by
  obtain ⟨xy,_,s⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, x.val i < y.val i := by
    by_contra! hn
    have e : x.val = y.val := funext fun i => le_antisymm (xy i) (hn i)
    rw [e] at s
    omega
  have le (a : Fin k) (_ : a ∈ univ) : x.val a + delta a i ≤ y.val a := by
    by_cases ha : a = i
    · subst a
      rw [delta_self]
      exact hi
    rw [delta_of_ne ha,add_zero]
    exact xy a
  have eq : ∑ a, (x.val a + delta a i) = ∑ a, y.val a := by
    rw [sum_add_distrib,s]
    simp [delta]
  exact ⟨i,fun a => ((sum_eq_sum_iff_of_le le).mp eq a (mem_univ _)).symm⟩

def Ready (p : ℕ) (x y : Shape k m) : Prop :=
  (∀ i, x.val i ≤ y.val i) ∧ (∑ i, y.val i) = (∑ i, x.val i) + (p+1)

def front (p : ℕ) (x y : Shape k m) :=
  univ.filter (fun z => Step 1 x z ∧ Step p z y)

def back (p : ℕ) (x y : Shape k m) :=
  univ.filter (fun z => Step p x z ∧ Step 1 z y)

def firstRows (x y : Shape k m) :=
  (rows x y).filter fun i => ∀ a b, a < b → y.val b ≤ x.val a + delta a i

def lastRows (x y : Shape k m) :=
  (rows x y).filter fun i => ∀ a b, a < b → y.val b ≤ x.val a + delta b i

theorem mem_front : z ∈ front p x y ↔ Step 1 x z ∧ Step p z y := by simp [front]
theorem mem_back : z ∈ back p x y ↔ Step p x z ∧ Step 1 z y := by simp [back]

theorem mem_first : i ∈ firstRows x y ↔ x.val i < y.val i ∧
    ∀ a b, a < b → y.val b ≤ x.val a + delta a i := by simp [firstRows,rows]

theorem mem_last : i ∈ lastRows x y ↔ x.val i < y.val i ∧
    ∀ a b, a < b → y.val b ≤ x.val a + delta b i := by simp [lastRows,rows]

theorem front_ready (h : z ∈ front p x y) : Ready p x y := by
  obtain ⟨⟨u,_,a⟩,⟨v,_,b⟩⟩ := mem_front.mp h
  exact ⟨fun i => (u i).trans (v i),by omega⟩

theorem back_ready (h : z ∈ back p x y) : Ready p x y := by
  obtain ⟨⟨u,_,a⟩,⟨v,_,b⟩⟩ := mem_back.mp h
  exact ⟨fun i => (u i).trans (v i),by omega⟩

theorem front_box (h : z ∈ front p x y) : ∃ i ∈ firstRows x y, Box x z i := by
  obtain ⟨a,b,hor,_⟩ := mem_front.mp h
  obtain ⟨i,hi⟩ := box_of_step a
  refine ⟨i,mem_first.mpr ⟨?_,?_⟩,hi⟩
  · have := b i
    rw [hi.inc] at this
    exact this
  intro u v huv
  rw [← hi u]
  exact hor u v huv

theorem back_box (h : z ∈ back p x y) : ∃ i ∈ lastRows x y, Box z y i := by
  obtain ⟨⟨a,hor,_⟩,b⟩ := mem_back.mp h
  obtain ⟨i,hi⟩ := box_of_step b
  refine ⟨i,mem_last.mpr ⟨?_,?_⟩,hi⟩
  · rw [hi.inc]
    exact Nat.succ_le_succ (a i)
  intro u v huv
  rw [hi v]
  exact Nat.add_le_add_right (hor u v huv) _

theorem first_shape (h : Ready p x y) (hi : i ∈ firstRows x y) :
    ∃ z ∈ front p x y, Box x z i := by
  obtain ⟨xy,s⟩ := h
  obtain ⟨inc,hor⟩ := mem_first.mp hi
  let w (a) := x.val a + delta a i
  have le (a) : w a ≤ y.val a := by
    by_cases e : a = i
    · subst a
      simpa only [w,delta_self] using Nat.succ_le_of_lt inc
    simpa only [w,delta_of_ne e,add_zero] using xy a
  have anti : Antitone w := by
    intro a b hab
    rcases hab.eq_or_lt with h|h
    · exact h ▸ le_rfl
    exact (le b).trans (hor _ _ h)
  let z : Shape k m := ⟨w,anti,fun a => (le a).trans (y.property.2 a)⟩
  have bz : Box x z i := fun _ => rfl
  have sz := bz.step.2.2
  exact ⟨z,mem_front.mpr ⟨bz.step,le,hor,by omega⟩,bz⟩

theorem last_shape (h : Ready p x y) (hi : i ∈ lastRows x y) :
    ∃ z ∈ back p x y, Box z y i := by
  obtain ⟨xy,s⟩ := h
  obtain ⟨inc,hor⟩ := mem_last.mp hi
  let w (b) := y.val b - delta b i
  have eq (b) : y.val b = w b + delta b i := by
    by_cases e : b = i
    · subst b
      simp only [w,delta_self]
      omega
    simp only [w,delta_of_ne e,tsub_zero,add_zero]
  have le (a) : x.val a ≤ w a := by
    by_cases e : a = i
    · subst a
      simp only [w,delta_self]
      omega
    simpa only [w,delta_of_ne e,tsub_zero] using xy a
  have strip (a b) (hab : a < b) : w b ≤ x.val a := by
    have h := hor a b hab
    rw [eq b] at h
    exact Nat.le_of_add_le_add_right h
  have anti : Antitone w := by
    intro a b hab
    rcases hab.eq_or_lt with h|h
    · exact h ▸ le_rfl
    exact (strip a b h).trans (le a)
  let z : Shape k m :=
    ⟨w,anti,fun b => (Nat.sub_le _ _).trans (y.property.2 b)⟩
  have bz : Box z y i := eq
  have sz := bz.step.2.2
  exact ⟨z,mem_back.mpr ⟨⟨le,strip,by omega⟩,bz.step⟩,bz⟩

end Schubert.KP.Local
