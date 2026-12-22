module

public import Schubert.BKPOrder

/-! # Boundary of the two-slot degree criterion -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

variable {x y : ℕ}

theorem tiny (hk : 0 < k) (hy : 0 < y) (lt : y < x) (hx : x ≤ m)
    (c : Fin s → ℕ) (pos : ∀ i, 0 < c i) (cap : ∀ i, c i < m)
    (tot : x+y+(∑ i,c i) = k*m)
    (thin : k = 1 ∨ s < k ∨ (k = 2 ∧ x = m)) : Criterion k m x y c := by
  let a := two x y c
  have hm : 0 < m := by omega
  have p : ∀ i, 0 < a i := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [a,two] using (hy.trans lt)
    | succ i =>
      cases i using Fin.cases with
      | zero => simpa [a,two] using hy
      | succ i => simpa [a,two] using pos i
  have q : ∀ i, a i ≤ m := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [a,two] using hx
    | succ i =>
      cases i using Fin.cases with
      | zero => simpa [a,two] using (lt.le.trans hx)
      | succ i => simpa [a,two] using (cap i).le
  have t : ∑ i, a i = k*m := by
    simp only [a,two,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    omega
  have small : s+2 ≤ k+1 ∨
      k ≤ (Finset.univ.filter fun i => a i = m).card + 1 := by
    rcases thin with h|h|⟨h,e⟩
    · omega
    · omega
    have step : 0 < (Finset.univ.filter fun i => a i = m).card :=
      Finset.card_pos.mpr ⟨0,by simp [a,two,e]⟩
    omega
  have data (i) : number k m a = 1 ∧ BGen.g k m (BCut.reduced a i) = 0 := by
    obtain ⟨d,γ,B,eval,_,_,_,one,zero,test,_⟩ := Special.one_input_evaluate k m _ a hk hm p q t i
    have hd := one.mp (test.mpr small)
    rw [BEval.evaluate_eq,zero hd,hd] at eval
    exact ⟨(Prod.mk.inj eval).1,(Prod.mk.inj (Prod.mk.inj eval).2).1.trans Nat.cast_zero⟩
  have fst : BCut.reduced a 0 = two (x-1) y c := by
    funext l
    cases l using Fin.cases <;> simp [BCut.reduced,a,two]
  have snd : BCut.reduced a (Fin.succ 0) = two x (y-1) c := by
    funext l
    cases l using Fin.cases with
    | zero => simp [BCut.reduced,a,two]
    | succ l => cases l using Fin.cases <;> simp only [BCut.reduced,a,two,Fin.succ_inj,Fin.cons_succ,Fin.cons_zero] <;> simp
  rw [Criterion,← fst,← snd,(data 0).2,(data _).2,(data 0).1]
  omega

end Schubert.KP
