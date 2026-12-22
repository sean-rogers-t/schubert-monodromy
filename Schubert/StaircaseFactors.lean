module

public import Schubert.StaircaseLift
public import Schubert.StaircasePotential

@[expose] public section

/-! # Factoring arbitrary nonzero data on one monotone path

At each horizontal step the two columns share the old endpoint. Pass
the ratio of their entries there to the next column factor. On every
path row the entry divided by the column factor is then constant,
including rows shared by more than two consecutive columns.
-/

noncomputable section
namespace Schubert.Staircase.Track
open Finset

variable {k m s : ℕ} (P : Track k m s) (j : Fin k)

/-- Nonzero values along all cells of the track. -/
def Live (X : Arr k m s) := ∀ i r, r ∈ P.cells i → X i r ≠ 0

variable {X : Arr k m s}

theorem live_on (h : P.Live X) (i : Fin s) (r : Fin (k+m)) (hr : r ∈ P.run i j) :
    X i r ≠ 0 := h i r ((P.mem i r).mpr ⟨j,mem_Icc.mp hr⟩)

def edge (X : Arr k m s) (t : Fin s) :=
  if h : t.val+1 < s then
    X ⟨t.val+1,h⟩ (P.node t.succ j) / X t (P.node t.succ j)
  else 1

def colScale (X : Arr k m s) (i : Fin s) := ∏ t ∈ Iio i, P.edge j X t

theorem edge_ne (h : P.Live X) (t : Fin s) : P.edge j X t ≠ 0 := by
  unfold edge
  split
  · rename_i hc
    apply div_ne_zero
    · exact P.live_on j h _ _ (mem_Icc.mpr ⟨le_rfl,P.step ⟨t.val+1,hc⟩ j⟩)
    · exact P.live_on j h _ _ (mem_Icc.mpr ⟨P.step _ _,le_rfl⟩)
  · exact one_ne_zero

theorem col_ne (h : P.Live X) (i : Fin s) : P.colScale j X i ≠ 0 :=
  prod_ne_zero_iff.mpr fun t _ => P.edge_ne j h t

theorem col_next (X : Arr k m s) (t l : Fin s) (h : t.val+1 = l.val) :
    P.colScale j X l =
      X l (P.node t.succ j) / X t (P.node t.succ j) * P.colScale j X t := by
  have e : Iio l = insert t (Iio t) := by
    ext v; simp only [mem_Iio,mem_insert]; omega
  have hlt : t.val+1 < s := by omega
  rw [colScale,e,prod_insert (by simp),edge,dite_eq_left hlt,
    show (⟨t.val+1,hlt⟩ : Fin s) = l from Fin.ext h]
  rfl

theorem ratio_le (h : P.Live X) {i l : Fin s} {r : Fin (k+m)} (lt : i ≤ l)
    (hi : r ∈ P.run i j) (hl : r ∈ P.run l j) :
    X i r / P.colScale j X i = X l r / P.colScale j X l := by
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    rcases lt.eq_or_lt with e|e
    · rw [e]
    let t : Fin s := ⟨l.val-1,by omega⟩
    have ht : t.val+1 = l.val := Nat.sub_add_cancel (by omega)
    have hit : i ≤ t := by omega
    have hr : r = P.node t.succ j := by
      refine le_antisymm ((mem_Icc.mp hi).2.trans (P.monotone j
        (Fin.succ_le_succ_iff.mpr hit))) ?_
      rw [show t.succ = l.castSucc from Fin.ext ht]
      exact (mem_Icc.mp hl).1
    have htr : r ∈ P.run t j := hr.symm ▸ (mem_Icc.mpr ⟨P.step t j,le_rfl⟩)
    rw [ih t (by omega) hit htr,P.col_next j X t l ht,← hr]
    have e₁ := P.live_on j h t r htr
    have e₂ := P.live_on j h l r hl
    have e₃ := P.col_ne j h t
    field_simp

theorem ratio (h : P.Live X) {i l : Fin s} {r : Fin (k+m)}
    (hi : r ∈ P.run i j) (hl : r ∈ P.run l j) :
    X i r / P.colScale j X i = X l r / P.colScale j X l :=
  (le_total i l).elim (fun e => P.ratio_le j h e hi hl)
    (fun e => (P.ratio_le j h e hl hi).symm)

open scoped Classical in
def rowScale (X : Arr k m s) (r : Fin (k+m)) :=
  if h : ∃ i, r ∈ P.run i j then X h.choose r / P.colScale j X h.choose else 0

theorem factor (h : P.Live X) {i : Fin s} {r : Fin (k+m)} (hr : r ∈ P.run i j) :
    P.colScale j X i * P.rowScale j X r = X i r := by
  classical
  have v : ∃ i, r ∈ P.run i j := ⟨i,hr⟩
  rw [rowScale,dite_eq_left v,P.ratio j h v.choose_spec hr,mul_div_cancel₀ _ (P.col_ne j h i)]

end Schubert.Staircase.Track
