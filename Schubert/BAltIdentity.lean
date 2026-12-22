module

public import Schubert.BAltDelta
public import Schubert.BAltRectangle
public import Schubert.BCutData
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Two equivalent numerical formulas for the Schubert curve

Apply the derivation sending each variable to its square to the
Vandermonde determinant times a product of complete functions. Evaluating
the rectangle coefficient on the two sides relates the sum of the
weighted one-part increases to the degree with an extra one-box factor.
No restriction on the sum or size of the parts is needed.
-/

noncomputable section
namespace Schubert.BAlt
open MvPolynomial Alternant Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

theorem too_large (k m : ℕ) [NeZero k] (b : ι → ℕ) (j : ι) (hj : m ≤ b j) :
    Presentation.number k m (BCut.raiseAt b j) = 0 := by
  have h : m < BCut.raiseAt b j j := by simp [BCut.raiseAt,hj]
  have e := Presentation.degree_formula (k:=k) (m:=m) (BCut.raiseAt b j)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Presentation.sigma_high h,
    zero_mul,map_zero] at e
  exact_mod_cast e.symm

private theorem raised_prod (k : ℕ) (b : ι → ℕ) (j : ι) :
    ∏ l, hsymm (Fin k) ℤ (BCut.raiseAt b j l) =
      hsymm (Fin k) ℤ (b j + 1) * ∏ l ∈ univ.erase j, hsymm (Fin k) ℤ (b l) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  congr 1
  · simp [BCut.raiseAt]
  · refine Finset.prod_congr rfl fun l hl => ?_
    rw [BCut.raiseAt,ite_eq_right (Finset.mem_erase.mp hl).1]

theorem identity (k m : ℕ) [NeZero k] (b : ι → ℕ) :
    ∑ j, ((b j : ℤ)+1) * (Presentation.number k m (BCut.raiseAt b j) : ℤ) =
      ((Fintype.card ι : ℤ) + m - k) * (Presentation.number k m (BCut.add b) : ℤ) := by
  let H := hsymm (Fin k) ℤ
  let F := ∏ j, H (b j)
  let r := exp (Presentation.rect k m)
  let h : ℤ := Presentation.number k m (BCut.add b)
  have sym : IsSymmetric F := by
    intro σ
    simp [F,H,rename_hsymm]
  have one : (delta k * (H 1 * F)).coeff r = h := by
    unfold h
    rw [Presentation.number_cast,integral,Fintype.prod_option]
    rfl
  have coeff_DF :
      (delta k * D F).coeff r =
        ∑ j, (((b j : ℤ)+1) * (Presentation.number k m (BCut.raiseAt b j) : ℤ) - h) := by
    unfold F
    rw [D_prod,Finset.mul_sum,coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let G := ∏ l ∈ univ.erase j, H (b l)
    have fact : H (b j) * G = F :=
      Finset.mul_prod_erase _ (fun l => H (b l)) (Finset.mem_univ j)
    have high : (delta k * (H (b j + 1) * G)).coeff r =
        (Presentation.number k m (BCut.raiseAt b j) : ℤ) := by
      rw [Presentation.number_cast,integral,raised_prod]
      rfl
    change (delta k * (D (hsymm (Fin k) ℤ (b j)) * G)).coeff r = _
    rw [D_complete,sub_mul,mul_sub,AddMonoidAlgebra.coeff_sub,sub_apply]
    have eq₁ : delta k * (C ((b j : ℤ)+1) * H (b j + 1) * G) =
        C ((b j : ℤ)+1) * (delta k * (H (b j + 1) * G)) := by ring
    have eq₂ : delta k * (H 1 * H (b j) * G) = delta k * (H 1 * F) := by
      rw [mul_assoc (H 1),fact]
    rw [eq₁,coeff_C_mul,high,eq₂,one]
  have key := coeff_rectangle m F sym
  change (D (delta k * F)).coeff r =
    ((m : ℤ)-1) * (H 1 * (delta k * F)).coeff r at key
  rw [D_mul,D_delta,AddMonoidAlgebra.coeff_add,add_apply,coeff_DF,
    mul_assoc (C _),coeff_C_mul,mul_assoc (delta k),one,mul_left_comm (H 1),one,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at key
  change _ = _ * h
  linear_combination key

end Schubert.BAlt
