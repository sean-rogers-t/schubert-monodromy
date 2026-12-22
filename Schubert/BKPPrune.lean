module

public import Schubert.BKPRational
public import Schubert.BKPDrop

@[expose] public section

/-! # Reducing the positive-genus test to strictly interior parts

Permuting the entries preserves both sides of the test. A zero entry
leaves the rank unchanged, while deleting a full-width entry decreases
the rank by one. The one-box deficit ensures that the new rank is positive.
-/

noncomputable section
namespace Schubert.KP
open Finset

variable {k m s : ℕ}

private theorem as_sum (p : Fin s → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ i, if p i then 1 else 0 := by
  simp [sum_boole]

theorem positive_perm (k m : ℕ) [NeZero k] (b : Fin s → ℕ) (e : Equiv.Perm (Fin s)) :
    positiveTest k m (b ∘ e) ↔ positiveTest k m b := by
  have g : BGen.g k m (b ∘ e) = BGen.g k m b :=
    BGen.g_padding e e.injective (fun _ => rfl) (fun i hi => (hi (e.surjective i)).elim) k m
  have card (p : ℕ → Prop) [DecidablePred p] :
      (univ.filter fun i => p ((b ∘ e) i)).card = (univ.filter fun i => p (b i)).card := by
    rw [as_sum,as_sum]
    exact Equiv.sum_comp e (fun i => if p (b i) then 1 else 0)
  have all : (∀ i, 0 < (b ∘ e) i → (b ∘ e) i ≠ m-1) ↔
      ∀ i, 0 < b i → b i ≠ m-1 :=
    (e.surjective.forall (p:=fun i => 0 < b i → b i ≠ m-1)).symm
  simp only [positiveTest,highGenus,g,card (· = m),card (fun n => 0 < n ∧ n < m),all]

theorem positive_zero (k : ℕ) [NeZero k] (hm : 0 < m) (b : Fin s → ℕ) :
    positiveTest k m (Fin.cons (α:=fun _ => ℕ) 0 b) ↔ positiveTest k m b := by
  have g : BGen.g k m b = BGen.g k m (Fin.cons (α:=fun _ => ℕ) 0 b) := by
    refine BGen.g_padding Fin.succ (Fin.succ_injective _) (fun i => by simp) ?_ k m
    intro j hj
    cases j using Fin.cases with
    | zero => simp
    | succ i => exact (hj ⟨i,rfl⟩).elim
  simp only [positiveTest,← g,highGenus,as_sum,Fin.sum_univ_succ,Fin.forall_fin_succ,
    Fin.cons_zero,Fin.cons_succ]
  simp [hm.ne]

theorem positive_full (k : ℕ) [NeZero k] (hm : 0 < m) (b : Fin s → ℕ) :
    positiveTest (k+1) m (Fin.cons (α:=fun _ => ℕ) m b) ↔ positiveTest k m b := by
  have ne : m ≠ m-1 := by omega
  simp only [positiveTest,genus_drop,highGenus,as_sum,Fin.sum_univ_succ,Fin.forall_fin_succ,
    Fin.cons_zero,Fin.cons_succ]
  simp [ne,Nat.one_add]

/-- It suffices to establish the test for sorted positive lists whose
entries are all smaller than the width. -/
theorem prune
    (base : ∀ {k m s : ℕ}, 0 < k → 0 < m → ∀ b : Fin s → ℕ,
      (∀ i, 0 < b i) → (∀ i, b i < m) → (∑ i, b i)+1 = k*m →
      Monotone b → positiveTest k m b)
    {k m s : ℕ} (hk : 0 < k) (hm : 0 < m) (b : Fin s → ℕ)
    (cap : ∀ i, b i ≤ m) (tot : (∑ i, b i)+1 = k*m) : positiveTest k m b := by
  induction s generalizing k with
  | zero =>
    exact base hk hm b (fun i => i.elim0) (fun i => i.elim0) tot (fun {i} => i.elim0)
  | succ s ih =>
    let := (⟨hk.ne'⟩ : NeZero k)
    by_cases inside : ∀ i, 0 < b i ∧ b i < m
    · apply (positive_perm k m b (Tuple.sort b)).mp
      refine base hk hm _ (fun i => (inside _).1) (fun i => (inside _).2) ?_ (Tuple.monotone_sort b)
      simpa only [Function.comp_apply,Equiv.sum_comp] using tot
    obtain ⟨j,hj⟩ := not_forall.mp inside
    let e := Equiv.swap 0 j
    let d := fun i : Fin s => b (e i.succ)
    have eq : b ∘ e = Fin.cons (α:=fun _ => ℕ) (b j) d := by
      funext i
      cases i using Fin.cases <;> simp [d,e]
    have rem : b j + (∑ i, d i) + 1 = k*m := by
      have sum := Equiv.sum_comp e b
      rw [Fin.sum_univ_succ,show e 0 = j by simp [e]] at sum
      exact (congrArg (· + 1) sum).trans tot
    apply (positive_perm k m b e).mp
    rw [eq]
    rcases show b j = 0 ∨ b j = m by have := cap j; omega with zero | full
    · rw [zero,positive_zero k hm]
      exact ih hk d (fun i => cap _) (by omega)
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.succ_mul] at rem
      have smaller : 0 < k := by
        by_contra! h
        rw [show k = 0 by omega,zero_mul] at rem
        omega
      let := (⟨smaller.ne'⟩ : NeZero k)
      rw [full,positive_full k hm]
      exact ih smaller d (fun i => cap _) (by omega)

end Schubert.KP
