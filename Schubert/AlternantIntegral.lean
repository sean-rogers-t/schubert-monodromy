module

public import Schubert.AlternantCoefficient
public import Schubert.AlternantSplit

@[expose] public section

/-! # The integer Vandermonde coefficient is the Pieri path count

This is a polynomial identity. It does not assume an identification of
the paths with the degree of any geometric intersection.
-/

noncomputable section
namespace Schubert.Alternant
open MvPolynomial Finset

variable {k s : ℕ} {x y : Fin k → ℕ}

/-- For any initial and final partitions, extraction at the final descending
weight counts all horizontal-strip trails between the partitions. -/
theorem coeff_product (hx : Antitone x) (hy : Antitone y) (a : Fin s → ℕ) :
    (alt (weight x) * ∏ i, hsymm (Fin k) ℤ (a i)).coeff (exp (weight y)) =
      (Nat.card (Trail x y a) : ℤ) := by
  induction s generalizing x with
  | zero =>
    rw [Trail.card_empty]
    simp only [prod_empty,univ_eq_empty,mul_one,coeff_alt hx hy]
    split <;> simp
  | succ s ih =>
    rw [Fin.prod_univ_succ,← mul_assoc,pieri hx,Finset.sum_mul,coeff_sum,
      Trail.card_succ,Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact ih d.property.anti (fun i : Fin s => a i.succ)

/-- The rectangle coefficient of a product of complete homogeneous
functions is the degree defined by the original column-height chains.
The factors may include zero degrees or have the wrong total degree. -/
theorem integral_eq (k m : ℕ) (a : Fin s → ℕ) :
    integral m (∏ i, hsymm (Fin k) ℤ (a i)) = (Pieri.degree k m a : ℤ) := by
  rw [integral,delta,coeff_product (x := (0 : Fin k → ℕ)) antitone_const antitone_const,Pieri.degree,
    Nat.card_congr Trail.rowsEquiv,Nat.card_congr Staircase.rowEquiv]

end Schubert.Alternant
