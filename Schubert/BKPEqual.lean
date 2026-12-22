module

public import Schubert.BKPFormula

/-! # Equal slots and the one-row boundary -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

open BGen BCut

theorem same_size (k m : ℕ) [NeZero k] (a : Fin s → ℕ) (i j : Fin s) (h : a i = a j) :
    g k m (reduced a i) = g k m (reduced a j) := by
  refine g_padding (Equiv.swap i j) (Equiv.swap i j).injective ?_ ?_ k m
  · intro l
    by_cases x : l = i
    · simp [x,reduced,h]
    by_cases y : l = j
    · have ne : i ≠ j := fun e => x (y.trans e.symm)
      simp [y,reduced,h,ne,ne.symm]
    rw [Equiv.swap_apply_of_ne_of_ne x y]
    simp [reduced,x,y]
  intro j hj
  exact (hj ((Equiv.swap i _).surjective j)).elim

theorem one_row (a : Fin s → ℕ)
    (hm : 0 < m) (pos : ∀ l, 0 < a l) (cap : ∀ l, a l ≤ m)
    (total : ∑ l, a l = 1 * m) (i : Fin s) : g 1 m (reduced a i) = 0 := by
  obtain ⟨d,γ,B,eq,_,_,_,one,zero,cases,_⟩ :=
    Special.one_input_evaluate 1 m s a one_pos hm pos cap total i
  have h := zero (one.mp (cases.mpr (Or.inr (by omega))))
  rw [BEval.evaluate_eq,h] at eq
  exact (Prod.mk.inj (Prod.mk.inj eq).2).1.trans (Nat.cast_zero)

end Schubert.KP
