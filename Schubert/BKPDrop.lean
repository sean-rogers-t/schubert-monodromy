module

public import Schubert.BKPFormula

@[expose] public section

/-! # Removing an initial full-width strip

The first strip of size `m` increases every column once. Subtracting
one from the subsequent column heights gives exactly the paths in the
shorter rectangle. The same deletion works in each degree entering the
genus formula, since increasing the full-width strip contributes zero.
-/

noncomputable section
namespace Schubert.KP
open Presentation Pieri

variable {k m s : ℕ} {a : Fin s → ℕ}

namespace Drop

private abbrev first (m : ℕ) (a : Fin s → ℕ) : Fin (s+1) → ℕ :=
  Fin.cons (α:=fun _ => ℕ) m a

private theorem one (P : Path (k+1) m (first m a)) (c : Fin m) :
    P.height (Fin.succ 0) c = 1 := by
  have lo := (P.mem_labels c 0).mp (P.maximal_mem (by simp [first]) c)
  have hi := (P.step 0 c).2
  rw [Fin.castSucc_zero,P.empty] at lo hi
  omega

private theorem pos (P : Path (k+1) m (first m a)) (t : Fin (s+1)) (c : Fin m) :
    1 ≤ P.height t.succ c := by
  have mono : Monotone P.height :=
    Fin.monotone_iff_le_succ.mpr (fun i c => (P.step i c).1)
  exact (one P c).symm.le.trans (mono (Fin.succ_le_succ_iff.mpr (Fin.zero_le t)) c)

private theorem shifted (P : Path (k+1) m (first m a)) (t : Fin (s+1)) :
    (∑ c, (P.height t.succ c - 1)) + m = ∑ c, P.height t.succ c := by
  have eq (c : Fin m) : P.height t.succ c - 1 + 1 = P.height t.succ c :=
    Nat.sub_add_cancel (pos P t c)
  simpa [Finset.sum_add_distrib] using
    congrArg (fun f : Fin m → ℕ => ∑ c, f c) (funext eq)

private def shorten (P : Path (k+1) m (first m a)) : Path k m a where
  height t c := P.height t.succ c - 1
  bound t c := Nat.sub_le_iff_le_add.mpr (P.bound _ _)
  empty c := by rw [one]
  full c := by rw [Fin.succ_last,P.full]; omega
  partition t _ _ h := Nat.sub_le_sub_right (P.partition _ h) _
  step i c := by
    have h := P.step i.succ c
    rw [Fin.castSucc_succ] at h
    omega
  size i := by
    have h := P.size i.succ
    rw [Fin.castSucc_succ,show first m a i.succ = a i from Fin.cons_succ _ _ _] at h
    have := shifted P i.succ
    have := shifted P i.castSucc
    omega

private def lengthen (P : Path k m a) : Path (k+1) m (first m a) where
  height := Fin.cons 0 (fun t c => P.height t c + 1)
  bound t c := by
    cases t using Fin.cases with
    | zero => simp
    | succ t => simpa using P.bound t c
  empty c := by simp
  full c := by rw [← Fin.succ_last,Fin.cons_succ,P.full]
  partition t := by
    cases t using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact antitone_const
    | succ t =>
      rw [Fin.cons_succ]
      exact fun _ _ h => Nat.add_le_add_right (P.partition _ h) _
  step i c := by
    cases i using Fin.cases with
    | zero => simp [P.empty]
    | succ i =>
      simp only [Fin.castSucc_succ,Fin.cons_succ]
      have := P.step i c
      omega
  size i := by
    cases i using Fin.cases with
    | zero => simp [first,P.empty]
    | succ i =>
      simp only [first,Fin.castSucc_succ,Fin.cons_succ,Finset.sum_add_distrib,P.size]
      omega

private def pathEquiv (k m : ℕ) (a : Fin s → ℕ) :
    Path (k+1) m (first m a) ≃ Path k m a where
  toFun := shorten
  invFun := lengthen
  left_inv P := by
    apply Pieri.Path.ext
    funext t c
    cases t using Fin.cases with
    | zero => simp [lengthen,P.empty]
    | succ t => simp [lengthen,shorten,Nat.sub_add_cancel (pos P t c)]
  right_inv P := by
    apply Pieri.Path.ext
    funext t c
    simp [shorten,lengthen]

end Drop

/-- A full-width first condition removes a row from the rectangle. -/
theorem number_drop (k m : ℕ) {s : ℕ} (a : Fin s → ℕ) :
    Presentation.number (k+1) m (Fin.cons (α:=fun _ => ℕ) m a) =
      Presentation.number k m a := by
  rw [Presentation.number_eq _ _ _ (Equiv.refl _),Presentation.number_eq _ _ _ (Equiv.refl _)]
  exact Nat.card_congr (Drop.pathEquiv k m a)

/-- The extra box can be taken just after the initial full-width strip. -/
theorem h_drop (k m : ℕ) (a : Fin s → ℕ) :
    BGen.h (k+1) m (Fin.cons (α:=fun _ => ℕ) m a) = BGen.h k m a := by
  rw [← BEval.h_eq,← BEval.h_eq,BEval.h,BEval.h,BEval.number_eq,BEval.number_eq,
    ← number_drop k m]
  simp only [Presentation.number,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [mul_left_comm]

theorem q_drop (k m : ℕ) [NeZero k] (a : Fin s → ℕ) (j : Fin s) :
    BGen.q (k+1) m (Fin.cons (α:=fun _ => ℕ) m a) j.succ = BGen.q k m a j := by
  rw [BGen.q_eq,BGen.q_eq,← number_drop k m]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [BCut.raiseAt,Ne.symm (Fin.succ_ne_zero j)]

/-- Removing a full-width first condition preserves the genus formula. -/
theorem genus_drop (k m : ℕ) [NeZero k] {s : ℕ} (a : Fin s → ℕ) :
    BGen.g (k+1) m (Fin.cons (α:=fun _ => ℕ) m a) = BGen.g k m a := by
  have zero : BGen.q (k+1) m (Fin.cons (α:=fun _ => ℕ) m a) 0 = 0 := by
    simp [BGen.q]
  simp only [BGen.g,Fintype.card_fin,h_drop,Fin.sum_univ_succ,zero,q_drop,Nat.cast_add,
    Nat.cast_one]
  ring

end Schubert.KP
