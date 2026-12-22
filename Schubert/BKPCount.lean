module

public import Schubert.BKPEnds
public import Schubert.BKPTrail

/-! # From horizontal-strip matrices to the signed genus number -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

theorem extra (k m : ℕ) (b : Fin s → ℕ) :
    (H 1 * product b : Mat k m) (empty k m) (rect k m) = BGen.h k m b := by
  let a : Fin (s+1) → ℕ := Fin.cons (α:=fun _ => ℕ) 1 b
  have e := product_number k m a
  rw [product_succ] at e
  simp only [a,Fin.cons_zero,Fin.cons_succ] at e
  rw [e,← BEval.h_eq,BEval.h,BEval.number_eq]

theorem larger (k m : ℕ) [NeZero k] (b : Fin s → ℕ) :
    pushed b (empty k m) (rect k m) = ∑ j, (BGen.q k m b j : ℤ) := by
  rw [pushed,Matrix.sum_apply]
  simp_rw [product_number,BGen.q_eq]

theorem telescope_count [NeZero k]
    (hc : ∀ p, (H 1 : Mat k m) * H p = H p * H 1)
    (he : ∀ p, (E p : Mat k m) = W * H p - H p * W + H p * H 1 - H (p+1))
    (b : Fin s → ℕ) :
    excess b (empty k m) (rect k m) =
      ((s:ℤ)-k+1) * BGen.h k m b - ∑ j, (BGen.q k m b j : ℤ) := by
  rw [telescope hc he, Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, W_first, W_last, slide hc, extra, larger, nsmul_eq_mul]
  ring

theorem excess_sum (b : Fin s → ℕ) :
    (excess b : Mat k m) = ∑ j, weighted (BCut.raiseAt b j) j := by
  induction s with
  | zero => simp [excess]
  | succ s ih =>
    rw [excess,Fin.sum_univ_succ,weighted_first _ (p:=b 0) (by simp [BCut.raiseAt])]
    dsimp only
    rw [ih,Finset.mul_sum]
    have h : (fun i : Fin s => BCut.raiseAt b 0 i.succ) = (fun i => b i.succ) := by
      funext i
      simp [BCut.raiseAt]
    rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have e : (fun l : Fin s => BCut.raiseAt b i.succ l.succ) =
        BCut.raiseAt (fun l : Fin s => b l.succ) i := by
      funext l
      simp [BCut.raiseAt]
    rw [weighted_later,e,show BCut.raiseAt b i.succ 0 = b 0 from
      ite_eq_right (Ne.symm (Fin.succ_ne_zero i))]

open Alternant

/-- A direct count. For each j, enlarge that strip by one box, enumerate
all the rectangle-filling trails, and weight by rows touched minus one. -/
def weightedPaths (k m : ℕ) (b : Fin s → ℕ) : ℤ :=
  ∑ j, ∑ T : Trail (0 : Fin k → ℕ) (fun _ => m) (BCut.raiseAt b j), rowWeight j T

theorem weighted_eq (k m : ℕ) (b : Fin s → ℕ) :
    weightedPaths k m b = excess b (empty k m) (rect k m) := by
  rw [excess_sum,Matrix.sum_apply]
  rfl

theorem weighted_nonneg (k m : ℕ) (b : Fin s → ℕ) : 0 ≤ weightedPaths k m b :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun T _ =>
    rowWeight_nonneg j (by simp [BCut.raiseAt]) T

end Schubert.KP
