module

public import Schubert.BKPRational
public import Schubert.BKPFour

/-!
# Vanishing of the genus in low rank and for short lists

Raising a suitable part produces a degree-one pencil. In the
four-condition rank-two case, first move boxes between the two
largest parts. Their sum is at least the width, so the larger part
can reach m−1 while the smaller one stays positive.
-/

@[expose] public section

noncomputable section
namespace Schubert.KP
open BCut BGen
open scoped Classical

variable {k m s : ℕ}

private theorem raise_zero (hk : 0 < k) (hm : 0 < m) (b : Fin s → ℕ) (i : Fin s)
    (pos : ∀ j, j ≠ i → 0 < b j) (cap : ∀ j, b j < m)
    (tot : (∑ j, b j) + 1 = k*m)
    (thin : k = 1 ∨ s ≤ k+1 ∨ (k = 2 ∧ b i = m-1)) : g k m b = 0 := by
  have p (j : Fin s) : 0 < raiseAt b i j := by
    by_cases e : j = i
    · simp [raiseAt,e]
    simpa [raiseAt,e] using pos j e
  have q (j : Fin s) : raiseAt b i j ≤ m := by
    have := cap j
    unfold raiseAt
    split <;> omega
  have small : s ≤ k+1 ∨
      k ≤ (Finset.univ.filter fun j => raiseAt b i j = m).card + 1 := by
    rcases thin with h|h|⟨h,e⟩
    · omega
    · exact Or.inl h
    have full : 0 < (Finset.univ.filter fun j => raiseAt b i j = m).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [raiseAt,e,Nat.sub_add_cancel hm]⟩⟩
    omega
  have back : reduced (raiseAt b i) i = b := by
    funext j
    by_cases e : j = i <;> simp [reduced,raiseAt,e]
  obtain ⟨d,γ,B,eq,_,_,_,one,zero,test,_⟩ := Special.one_input_evaluate k m s
    (raiseAt b i) hk hm p q ((raise_sum b i).trans tot) i
  have h := zero (one.mp (test.mpr small))
  rw [BEval.evaluate_eq,back,h] at eq
  exact (Prod.mk.inj (Prod.mk.inj eq).2).1.trans Nat.cast_zero

/-- A rank-one problem, a short list, or a rank-two condition one
short of the width admits a degree-one completion. -/
theorem low_rank (hk : 0 < k) (hm : 0 < m) (b : Fin s → ℕ)
    (pos : ∀ i, 0 < b i) (cap : ∀ i, b i < m) (tot : (∑ i, b i) + 1 = k*m)
    (thin : k = 1 ∨ s ≤ k+1 ∨ (k = 2 ∧ ∃ i, b i = m-1)) : g k m b = 0 := by
  cases s with
  | zero =>
    let := (⟨hk.ne'⟩ : NeZero k)
    let a : Fin 1 → ℕ := fun _ => 0
    have pad : g k m b = g k m a :=
      g_padding (fun j : Fin 0 => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
        (fun _ _ => rfl) k m
    rw [pad]
    exact raise_zero hk hm a 0 (fun j ne => (ne (Subsingleton.elim _ _)).elim)
      (fun _ => hm) (by simpa [a] using tot) (Or.inr (Or.inl (by omega)))
  | succ s =>
    rcases thin with h|h|⟨h,i,hi⟩
    · exact raise_zero hk hm b 0 (fun j _ => pos j) cap tot (Or.inl h)
    · exact raise_zero hk hm b 0 (fun j _ => pos j) cap tot (Or.inr (Or.inl h))
    exact raise_zero hk hm b i (fun j _ => pos j) cap tot (Or.inr (Or.inr ⟨h,hi⟩))

private theorem pair_zero (hm : 0 < m) (p q : ℕ) (c : Fin 2 → ℕ)
    (pos : ∀ i, 0 < c i) (cap : ∀ i, c i < m)
    (big : m ≤ p + q) (order : q ≤ p) (small : p < m)
    (tot : p + q + (∑ i, c i) + 1 = 2*m) : g 2 m (two p q c) = 0 := by
  induction q generalizing p with
  | zero => omega
  | succ q ih =>
    by_cases top : p = m-1
    · refine low_rank (by decide) hm _ ?_ ?_ ?_ (Or.inr (Or.inr ⟨rfl,0,by simp [two,top]⟩))
      · intro i
        cases i using Fin.cases with
        | zero => simp [two]; omega
        | succ i =>
          cases i using Fin.cases with
          | zero => simp [two]
          | succ i => simpa [two] using pos i
      · intro i
        cases i using Fin.cases with
        | zero => simpa [two] using small
        | succ i =>
          cases i using Fin.cases with
          | zero => simpa [two] using order.trans_lt small
          | succ i => simpa [two] using cap i
      simp only [two,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at *
      omega
    have step := transfer (k:=2) le_rfl (Nat.succ_pos q) order small c
    rw [gain_two,sub_eq_zero] at step
    exact step.trans (ih (p+1) (by omega) (by omega) (by omega) (by omega))

/-- In rank two all lists of four positive submaximal parts give genus zero. -/
theorem four_zero (hm : 0 < m) (b : Fin 4 → ℕ)
    (pos : ∀ i, 0 < b i) (cap : ∀ i, b i < m)
    (tot : (∑ i, b i) + 1 = 2*m) : g 2 m b = 0 := by
  let e := Tuple.sortDesc b
  let t := b ∘ e
  let p := t 0
  let q := t (Fin.succ 0)
  let c (i : Fin 2) := t i.succ.succ
  have order : Antitone t := Tuple.antitone_sortDesc b
  have first : q ≤ p := order (Fin.zero_le _)
  have tail : (∑ i, c i) ≤ p+q := by
    rw [Fin.sum_univ_two]
    exact Nat.add_le_add (order (by decide)) (order (by decide))
  have total : p+q+(∑ i, c i)+1 = 2*m := by
    have h : (∑ i, t i) + 1 = 2*m := by
      simp only [t,Function.comp_apply,Equiv.sum_comp,tot]
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at h
    rw [add_assoc p q]
    exact h
  have reorder : g 2 m (two p q c) = g 2 m b := by
    refine g_padding e e.injective ?_ (fun j hj => (hj (e.surjective j)).elim) 2 m
    intro i
    cases i using Fin.cases with
    | zero => simp [two,p,t]
    | succ i =>
      cases i using Fin.cases <;> simp [two,q,c,t]
  rw [← reorder]
  exact pair_zero hm p q c (fun i => pos _) (fun i => cap _) (by omega) first (cap _) total

end Schubert.KP
