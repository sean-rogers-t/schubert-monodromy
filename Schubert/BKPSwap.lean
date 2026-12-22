module

public import Schubert.BKPOrder

/-!
# Comparing two slots in their original positions

A single permutation places the two chosen conditions first. Both
relaxations, the original problem and the shifted problem then have
the same tail, even if lowering a condition creates a zero strip.
-/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {s : ℕ}

/-- Increase position i by one and decrease position j by one. -/
def shifted (a : Fin s → ℕ) (i j l : Fin s) :=
  if l = i then a l + 1 else if l = j then a l - 1 else a l

theorem criterion_swap (k m : ℕ) [NeZero k] (a : Fin s → ℕ)
    (pos : ∀ l, 0 < a l) (cap : ∀ l, a l ≤ m) (total : (∑ l, a l) = k*m)
    (i j : Fin s) (lt : a j < a i)
    (allc : ∀ {n : ℕ} (c : Fin n → ℕ), (∀ l, 0 < c l) → (∀ l, c l ≤ m) →
      a i + a j + (∑ l, c l) = k*m → Criterion k m (a i) (a j) c) :
    (BGen.g k m (BCut.reduced a j) < BGen.g k m (BCut.reduced a i) ↔
      number k m (shifted a i j) + 1 < number k m a) := by
  have ne : i ≠ j := fun eq => lt.ne (congrArg a eq.symm)
  match s with
  | 0 => exact i.elim0
  | 1 => exact (ne (Subsingleton.elim _ _)).elim
  | n+2 =>
    obtain ⟨e,hi,hj⟩ := PenMotion.pair_perm
      (show (0 : Fin (n+2)) ≠ (0 : Fin (n+1)).succ by simp) ne
    let tail (b : Fin (n+2) → ℕ) (l : Fin n) := b (e l.succ.succ)
    have perm (b : Fin (n+2) → ℕ) : b ∘ e = two (b i) (b j) (tail b) := by
      funext l
      cases l using Fin.cases with
      | zero => simp [two,hi]
      | succ l =>
        cases l using Fin.cases with
        | zero => simp only [Function.comp_apply,two,hj,Fin.cons_succ,Fin.cons_zero]
        | succ l => simp [two,tail]
    have genus (b : Fin (n+2) → ℕ) :
        BGen.g k m b = BGen.g k m (two (b i) (b j) (tail b)) := by
      symm
      exact BGen.g_padding e e.injective (fun l => congrFun (perm b) l)
        (fun l hl => (hl (e.surjective l)).elim) k m
    have degree (b : Fin (n+2) → ℕ) :
        number k m b = number k m (two (b i) (b j) (tail b)) := by
      rw [number_eq _ _ _ e,perm,number_eq _ _ _ (Equiv.refl _)]
      rfl
    have ni (l : Fin n) : e l.succ.succ ≠ i := hi ▸ e.injective.ne (by simp)
    have nj (l : Fin n) : e l.succ.succ ≠ j := hj ▸ e.injective.ne
      (fun h => Fin.succ_ne_zero l (Fin.succ_inj.mp h))
    have ti : tail (BCut.reduced a i) = tail a := by
      funext l
      simp [tail,BCut.reduced,ni]
    have tj : tail (BCut.reduced a j) = tail a := by
      funext l
      simp [tail,BCut.reduced,nj]
    have ts : tail (shifted a i j) = tail a := by
      funext l
      simp [tail,shifted,ni,nj]
    have sum : a i + a j + (∑ l, tail a l) = k*m := by
      have eq := (Equiv.sum_comp e a).trans total
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ,hi,hj] at eq
      rw [add_assoc]
      exact eq
    have test := allc (tail a) (fun l => pos _) (fun l => cap _) sum
    rw [genus (BCut.reduced a j),genus (BCut.reduced a i),degree (shifted a i j),
      degree a,tj,ti,ts]
    simpa only [Criterion,BCut.reduced,shifted,ne,ne.symm,ite_false,ite_true] using test

end Schubert.KP
