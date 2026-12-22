module

public import Schubert.BKPProduct

/-! # Move a marked box through an arbitrary chain of horizontal strips -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

def pushed (b : Fin s → ℕ) : Mat k m := ∑ i, product (BCut.raiseAt b i)

/-- Sum of weighted paths with precisely one enlarged strip. At the
enlarged strip, the weight is the number of rows touched minus one. -/
def excess : {s : ℕ} → (Fin s → ℕ) → Mat k m
  | 0, _ => 0
  | n+1, b =>
    let c := fun i : Fin n => b i.succ
    E (b 0) * product c + H (b 0) * excess c

theorem pushed_succ (b : Fin (s+1) → ℕ) :
    (pushed b : Mat k m) =
      H (b 0 + 1) * product (fun i : Fin s => b i.succ) +
      H (b 0) * pushed (fun i : Fin s => b i.succ) := by
  simp only [pushed, Fin.sum_univ_succ, Finset.mul_sum, product_succ]
  simp [BCut.raiseAt,Ne.symm (Fin.succ_ne_zero _)]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  funext j
  simp [BCut.raiseAt]

/-- The two local identities telescope. No endpoint hypotheses are used. -/
theorem telescope
    (hc : ∀ p, (H 1 : Mat k m) * H p = H p * H 1)
    (he : ∀ p, (E p : Mat k m) = W * H p - H p * W + H p * H 1 - H (p+1))
    (b : Fin s → ℕ) :
    (excess b : Mat k m) =
      W * product b - product b * W + s • (H 1 * product b) - pushed b := by
  induction s with
  | zero => simp [excess,product_zero,pushed]
  | succ s ih =>
    rw [excess,pushed_succ,product_succ]
    dsimp only
    rw [he,ih,add_smul,one_smul,← mul_assoc (H 1),hc]
    simp only [mul_add,mul_sub,mul_smul_comm,sub_mul,add_mul,mul_assoc]
    abel

end Schubert.KP
