module

public import Schubert.AlternantDelete
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-!
# The signed elementary factor

The l-th coefficient of ∏ j ∈ A, (1 − Xⱼ z) is the signed elementary
function in the variables indexed by A. Convolution with the complete
functions removes precisely those variables. All edge degrees, including
negative indices on complete functions, are covered by the shifted form.
-/

noncomputable section
namespace Schubert.Alternant.Delete
open MvPolynomial Finset

variable {k : ℕ}

def factors (A : Finset (Fin k)) : Polynomial (MvPolynomial (Fin k) ℤ) :=
  ∏ j ∈ A, (1 - Polynomial.X * Polynomial.C (X j))

theorem factors_insert {A : Finset (Fin k)} {j : Fin k} (hj : j ∉ A) :
    factors (insert j A) = factors A - Polynomial.X * (Polynomial.C (X j) * factors A) := by
  rw [factors,prod_insert hj,sub_mul,one_mul,mul_assoc]
  rfl

theorem factors_vanish (A : Finset (Fin k)) (n : ℕ) (ht : A.card < n) :
    (factors A).coeff n = 0 := by
  induction A using Finset.induction_on generalizing n with
  | empty =>
    rw [factors,prod_empty,Polynomial.coeff_one,ite_eq_right (by omega)]
  | @insert j A hj ih =>
    rw [card_insert_of_notMem hj] at ht
    cases n with
    | zero => omega
    | succ n =>
      rw [factors_insert hj,Polynomial.coeff_sub,Polynomial.coeff_X_mul,Polynomial.coeff_C_mul,
        ih _ (by omega),ih _ (by omega),mul_zero,sub_zero]

theorem convolution (A : Finset (Fin k)) (r d : ℕ) :
    ∑ l ∈ range (A.card+1), (factors A).coeff l * h k r (d+l) = shifted A r d := by
  induction A using Finset.induction_on generalizing d with
  | empty =>
    simp [factors,shifted,h,rest_empty]
  | @insert j A hj ih =>
    rw [factors_insert hj,card_insert_of_notMem hj,shifted_remove hj]
    simp only [Polynomial.coeff_sub,sub_mul,sum_sub_distrib]
    congr 1
    · rw [sum_range_succ,factors_vanish A _ (lt_add_one _),zero_mul,add_zero,ih]
    · rw [sum_range_succ',Polynomial.coeff_X_mul_zero,zero_mul,add_zero,← ih (d+1),mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [Polynomial.coeff_X_mul,Polynomial.coeff_C_mul,mul_assoc]
      congr 3
      omega

/-- The coefficient identity for the row omitting variable i. -/
theorem one_variable (i : Fin k) (r : ℕ) :
    ∑ l ∈ range k, (factors (univ.erase i)).coeff l * h k r l = X i ^ r := by
  have eq := convolution (univ.erase i) r 0
  have card : (univ.erase i).card + 1 = k := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    have := i.isLt
    omega
  simpa only [card,zero_add,shifted,Nat.zero_le,ite_true,Nat.sub_zero,rest_last] using eq

end Schubert.Alternant.Delete
