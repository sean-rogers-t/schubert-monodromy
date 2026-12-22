module

public import Schubert.StaircaseChain

@[expose] public section

/-! # The maximal endpoint profile of a chain-avoiding set of cells

For each prefix, row j records the largest endpoint of any decreasing
chain of length j+1. An empty chain family starts at row k−1−j.
Adjacent endpoints strictly interlace across a new column.
-/

noncomputable section
namespace Schubert.Staircase
open Finset

variable {k m s : ℕ} {a : Fin s → ℕ}

structure Track (k m s : ℕ) where
  node : Fin (s+1) → Fin k → Fin (k+m)
  start : ∀ j, (node 0 j).val = k-1-j.val
  bound : ∀ t j, (node t j).val + j.val < k+m
  step : ∀ i : Fin s, ∀ j, node i.castSucc j ≤ node i.succ j
  gap : ∀ i : Fin s, ∀ j l, j < l → node i.succ l < node i.castSucc j

variable (C : Cells k m s)

open scoped Classical in
def ends (j t : ℕ) := (univ : Finset (Fin (k+m))).filter fun r => Ends C j t r

def height (t : ℕ) (j : Fin k) : ℕ :=
  max (k-1-j.val) ((ends C j.val t).sup Fin.val)

theorem le_height (t : ℕ) (j : Fin k) : k-1-j.val ≤ height C t j :=
  le_max_left _ _

theorem Ends.le {C : Cells k m s} {t : ℕ} {j : Fin k} {r : Fin (k+m)}
    (h : Ends C j.val t r) : r.val ≤ height C t j := by
  classical
  exact (le_sup (f:=Fin.val) (show r ∈ ends C j.val t from
    mem_filter.mpr ⟨mem_univ _,h⟩)).trans (le_max_right _ _)

theorem height_cases (t : ℕ) (j : Fin k) :
    height C t j = k-1-j.val ∨ ∃ r, Ends C j.val t r ∧ height C t j = r.val := by
  classical
  unfold height
  by_cases h : (ends C j.val t).sup Fin.val ≤ k-1-j.val
  · exact Or.inl (max_eq_left h)
  · have lt := not_le.mp h
    obtain ⟨r,hr,_⟩ := Finset.lt_sup_iff.mp lt
    obtain ⟨x,hx,ex⟩ := exists_mem_eq_sup _ ⟨r,hr⟩ Fin.val
    exact Or.inr ⟨x,(mem_filter.mp hx).2,(max_eq_right lt.le).trans ex⟩

theorem height_mono {t u : ℕ} (lt : t ≤ u) (j : Fin k) :
    height C t j ≤ height C u j := by
  rcases height_cases C t j with e|⟨r,h,e⟩
  · exact e.le.trans (le_height _ _ _)
  · exact e.le.trans (h.mono lt).le

theorem height_bound (t : ℕ) (j : Fin k) : height C t j + j.val < k+m := by
  rcases height_cases C t j with e|⟨r,h,e⟩
  · omega
  · rw [e]; exact h.bound

theorem height_gap_one (t : ℕ) (j l : Fin k) (hl : l.val = j.val+1) :
    height C (t+1) l < height C t j := by
  rcases height_cases C (t+1) l with e|⟨r,h,e⟩
  · have := le_height C t j
    omega
  · rw [hl] at h
    obtain ⟨p,lt,hp⟩ := h.drop
    exact e.trans_lt ((Fin.lt_def.mp lt).trans_le hp.le)

theorem height_gap (t : ℕ) (j l : Fin k) (h : j < l) :
    height C (t+1) l < height C t j := by
  cases k with
  | zero => omega
  | succ k =>
    induction l using Fin.induction with
    | zero => exact False.elim ((Fin.not_lt_zero _) h)
    | succ l ih =>
      by_cases e : l.castSucc = j
      · subst j; exact height_gap_one C t _ _ rfl
      · have jl : j < l.castSucc := lt_of_le_of_ne
          (Fin.le_def.mpr (Nat.le_of_lt_succ (Fin.lt_def.mp h))) (Ne.symm e)
        exact (height_gap_one C t l.castSucc l.succ rfl).trans_le
          ((height_mono C (Nat.le_succ t) l.castSucc).trans (ih jl).le)

def profile : Track k m s where
  node t j := ⟨height C t.val j,by have := height_bound C t.val j; omega⟩
  start j := by
    rcases height_cases C 0 j with h|⟨_,⟨x,_,_,_,_,lt,_⟩,_⟩
    · exact h
    · omega
  bound t j := height_bound C t.val j
  step i j := height_mono C (Nat.le_succ _) j
  gap i j l h := height_gap C i.val j l h

end Schubert.Staircase
