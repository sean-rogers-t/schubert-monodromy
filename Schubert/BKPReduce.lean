module

public import Schubert.BKPOrder
public import Schubert.BKPDrop

@[expose] public section

/-! # Sorting the common tail and removing full-width strips

Use the same tail in the two genus terms and both degrees in the test.
The distinguished entries may be zero or exceed the width in these
formulas. Only the undisplaced tail is subject to the width bound.
-/

noncomputable section
namespace Schubert.KP
open Presentation

variable {k m s x y : ℕ}

namespace Reduce

private theorem reorder (k m : ℕ) [NeZero k] (b : Fin s → ℕ) (e : Equiv.Perm (Fin s)) :
    BGen.g k m (b ∘ e) = BGen.g k m b ∧ number k m (b ∘ e) = number k m b := by
  constructor
  · exact BGen.g_padding e e.injective (fun _ => rfl) (fun i hi => (hi (e.surjective i)).elim) k m
  unfold number
  rw [← Equiv.prod_comp e (fun i => MvPolynomial.hsymm (Fin k) ℤ (b i))]
  rfl

theorem perm (k m : ℕ) [NeZero k] {b c : Fin s → ℕ}
    (h : (List.ofFn b).Perm (List.ofFn c)) :
    BGen.g k m b = BGen.g k m c ∧ number k m b = number k m c := by
  have eq : b ∘ Tuple.sort b = c ∘ Tuple.sort c := by
    apply List.ofFn_injective
    have hb := (Tuple.sort b).ofFn_comp_perm b
    have hc := (Tuple.sort c).ofFn_comp_perm c
    exact ((hb.trans h).trans hc.symm).eq_of_pairwise'
      (Tuple.monotone_sort b).sortedLE_ofFn.pairwise
      (Tuple.monotone_sort c).sortedLE_ofFn.pairwise
  obtain ⟨gb,nb⟩ := reorder k m b (Tuple.sort b)
  obtain ⟨gc,nc⟩ := reorder k m c (Tuple.sort c)
  rw [eq] at gb nb
  exact ⟨gb.symm.trans gc,nb.symm.trans nc⟩

private theorem tail_perm (x y : ℕ) {b c : Fin s → ℕ}
    (h : (List.ofFn b).Perm (List.ofFn c)) :
    (List.ofFn (two x y b)).Perm (List.ofFn (two x y c)) := by
  simp only [two,List.ofFn_succ,Fin.cons_succ,Fin.cons_zero]
  exact (h.cons y).cons x

private theorem rotate (m x y : ℕ) (c : Fin s → ℕ) :
    (List.ofFn (two x y (Fin.cons (α:=fun _ => ℕ) m c))).Perm
      (List.ofFn (Fin.cons (α:=fun _ => ℕ) m (two x y c))) := by
  simp only [two,List.ofFn_succ,Fin.cons_succ,Fin.cons_zero]
  exact ((List.Perm.swap m y (List.ofFn c)).cons x).trans (List.Perm.swap m x _)

end Reduce

/-- The test is invariant under any permutation of the common tail. -/
theorem criterion_perm (k m x y : ℕ) [NeZero k] {b c : Fin s → ℕ}
    (h : (List.ofFn b).Perm (List.ofFn c)) :
    Criterion k m x y b ↔ Criterion k m x y c := by
  have eq (p q : ℕ) := Reduce.perm k m (Reduce.tail_perm p q h)
  unfold Criterion
  rw [(eq x (y-1)).1,(eq (x-1) y).1,(eq (x+1) (y-1)).2,(eq x y).2]

/-- A maximal stationary condition removes a row in all four terms. -/
theorem criterion_drop (k m x y : ℕ) [NeZero k] (c : Fin s → ℕ) :
    Criterion (k+1) m x y (Fin.cons (α:=fun _ => ℕ) m c) ↔ Criterion k m x y c := by
  have eq (p q : ℕ) := Reduce.perm (k+1) m (Reduce.rotate m p q c)
  unfold Criterion
  rw [(eq x (y-1)).1,(eq (x-1) y).1,(eq (x+1) (y-1)).2,(eq x y).2,
    genus_drop,genus_drop,number_drop,number_drop]

/-- It suffices to prove the adjacent test for a sorted tail containing
only conditions strictly smaller than the width. -/
theorem criterion_reduce
    (sorted : ∀ {k m x y s : ℕ}, 0 < k → 0 < y → y < x → x ≤ m →
      ∀ c : Fin s → ℕ, (∀ i, 0 < c i) → (∀ i, c i < m) →
      x+y+(∑ i, c i) = k*m → Monotone c → Criterion k m x y c)
    {k m x y s : ℕ} (hk : 0 < k) (hy : 0 < y) (lt : y < x) (hx : x ≤ m)
    (c : Fin s → ℕ) (pos : ∀ i, 0 < c i) (cap : ∀ i, c i ≤ m)
    (tot : x+y+(∑ i, c i) = k*m) : Criterion k m x y c := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    by_cases strict : ∀ i, c i < m
    · apply (criterion_perm _ _ _ _ ((Tuple.sort c).ofFn_comp_perm c)).mp
      refine sorted hk hy lt hx _ (fun i => pos _) (fun i => strict _) ?_ (Tuple.monotone_sort c)
      simpa only [Function.comp_apply,Equiv.sum_comp] using tot
    push Not at strict
    obtain ⟨j,hj⟩ := strict
    cases s with
    | zero => exact j.elim0
    | succ s =>
      let e := Equiv.swap 0 j
      let d := fun i : Fin s => c (e i.succ)
      have front : c (e 0) = m := by simpa [e] using le_antisymm (cap j) hj
      have rem : x+y+(∑ i, d i) = k*m := by
        have sum := Equiv.sum_comp e c
        rw [Fin.sum_univ_succ,front] at sum
        rw [Nat.succ_mul] at tot
        unfold d
        omega
      have smaller : 0 < k := by
        by_contra! h
        rw [show k = 0 by omega,zero_mul] at rem
        omega
      let := (⟨smaller.ne'⟩ : NeZero k)
      have eq : c ∘ e = Fin.cons (α:=fun _ => ℕ) m d := by
        funext i
        cases i using Fin.cases <;> simp only [Function.comp_apply,Fin.cons_zero,Fin.cons_succ,
          front,d]
      apply (criterion_perm _ _ _ _ (e.ofFn_comp_perm c)).mp
      rw [eq,criterion_drop]
      exact ih smaller d (fun _ => pos _) (fun _ => cap _) rem

end Schubert.KP
