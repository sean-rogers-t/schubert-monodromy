module

public import Schubert.BKPPrune
public import Schubert.BKPLow
public import Schubert.BKPExtremes

/-! # The precise genus-zero range -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

theorem trimmed_iff (k m : ℕ) (b : Fin s → ℕ) (pos : ∀ i, 0 < b i) (cap : ∀ i, b i < m) :
    highGenus k m b ↔
      (3 ≤ k ∧ k+2 ≤ s) ∨ (k = 2 ∧ 5 ≤ s ∧ ∀ i, b i ≠ m-1) := by
  have f : (Finset.univ.filter fun i => b i = m) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun i hi => (cap i).ne (Finset.mem_filter.mp hi).2
  have u : (Finset.univ.filter fun i => 0 < b i ∧ b i < m) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => ⟨pos i,cap i⟩)
  simp only [highGenus,f,u]
  simp [pos]

theorem sorted_test (hk : 0 < k) (hm : 0 < m) (b : Fin s → ℕ)
    (pos : ∀ i, 0 < b i) (cap : ∀ i,b i < m)
    (tot : (∑ i,b i)+1 = k*m) (hb : Monotone b) : positiveTest k m b := by
  rw [positiveTest,trimmed_iff k m b pos cap]
  by_cases thin : k=1 ∨ s ≤ k+1 ∨ (k=2 ∧ ∃ i,b i=m-1)
  · rw [low_rank hk hm b pos cap tot thin]
    rcases thin with h|h|⟨h,i,hi⟩
    · omega
    · omega
    simp [h,show ¬(∀ i, b i ≠ m-1) from fun he => he i hi]
  by_cases four : k = 2 ∧ s = 4
  · obtain ⟨rfl,rfl⟩ := four
    rw [four_zero hm b pos cap tot]
    omega
  have h : 2 ≤ k ∧ k+2 ≤ s := by omega
  have lo : k = 2 → (∀ i, b i ≠ m-1) ∧ 5 ≤ s := by
    intro e
    exact ⟨fun i hi => thin (.inr (.inr ⟨e,i,hi⟩)),by omega⟩
  have test : (3 ≤ k ∧ k+2 ≤ s) ∨ (k=2 ∧ 5 ≤ s ∧ ∀ i,b i ≠ m-1) := by
    by_cases e : k=2
    · exact .inr ⟨e,(lo e).2,(lo e).1⟩
    exact .inl ⟨by omega,h.2⟩
  refine iff_of_true ?_ test
  obtain _|_|s := s
  · omega
  · omega
  exact Extremes.positive_sorted h.1 (by omega) b pos cap tot hb
    (fun e => ⟨(lo e).1,by have := lo e; omega⟩)

/-- For every relaxed list, even with multiple zero and full-width
parts, the sign of the genus requires no Schubert degree evaluations. -/
theorem classify (hk : 0 < k) (hm : 0 < m) (b : Fin s → ℕ)
    (cap : ∀ i,b i ≤ m) (tot : (∑ i,b i)+1 = k*m) :
    0 < BGen.g k m b ↔ highGenus k m b :=
  prune sorted_test hk hm b cap tot

end Schubert.KP
