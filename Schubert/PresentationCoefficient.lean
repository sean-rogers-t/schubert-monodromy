module

public import Schubert.PresentationBasic
public import Schubert.AlternantIncrement

@[expose] public section

/-!
# Orientation and vanishing on alternants with a high column
-/

noncomputable section
namespace Schubert.Presentation
open MvPolynomial Finset Alternant

variable {k m s : ℕ}


theorem high_power {v : Fin k →₀ ℕ} {i : Fin k} {n : ℕ} (h : v i < n)
    (q : MvPolynomial (Fin k) ℤ) : (X i ^ n * q).coeff v = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun d hd => ?_
  have sum : d.1 + d.2 = v := Finset.mem_antidiagonal.mp hd
  have ne : d.1 ≠ Finsupp.single i n := by
    intro e
    have z := DFunLike.congr_fun sum i
    rw [e,add_apply,Finsupp.single_eq_same] at z
    omega
  simp [X_pow_eq_monomial,coeff_monomial,ne]

theorem high_column_of (y : Fin k → ℕ) (bound : ∀ i, y i ≤ m) (b : Fin k → ℕ) (j : Fin k) (high : k+m ≤ b j)
    (q : MvPolynomial (Fin k) ℤ) :
    (alt b * q).coeff (exp (weight y)) = 0 := by
  rw [alt,Matrix.det_apply',Finset.sum_mul,coeff_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  simp only [Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have h : exp (weight y) (σ j) < b j := by
    have := bound (σ j)
    simp only [exp_apply,weight]
    omega
  rw [← mul_assoc,mul_comm _ (X _ ^ _),mul_assoc,mul_assoc]
  exact high_power h _

theorem high_column (b : Fin k → ℕ) (j : Fin k) (high : k+m ≤ b j)
    (q : MvPolynomial (Fin k) ℤ) :
    (alt b * q).coeff (exp (rect k m)) = 0 :=
  high_column_of (fun _ => m) (fun _ => le_rfl) b j high q

theorem self_coeff (b : Fin k → ℕ) (inj : Function.Injective b) :
    (alt b).coeff (exp b) = 1 := by
  rw [alt,Matrix.det_apply',coeff_sum,Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp [Alternant.prod_eq,coeff_monomial]
  · intro σ _ ne
    have h : exp b ≠ exp (b ∘ σ.symm) := by
      intro eq
      apply ne
      apply Equiv.ext
      intro i
      have hx := DFunLike.congr_fun eq (σ i)
      simpa using inj (show b (σ i) = b (σ.symm (σ i)) from hx)
    have pr : ∏ j, (X (σ j) : MvPolynomial (Fin k) ℤ) ^ b j =
        monomial (exp (b ∘ σ.symm)) 1 := by
      rw [← Alternant.prod_eq]
      refine Fintype.prod_equiv σ _ _ fun i => ?_
      simp
    simp only [Matrix.of_apply,pr]
    rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin k) ℤ),coeff_C_mul]
    simp [coeff_monomial,h]

theorem rect_inj : Function.Injective (rect k m) := by
  intro i j eq
  apply Fin.ext
  simp only [rect, weight] at eq
  omega

theorem nonzero_delta (k : ℕ) : delta k ≠ 0 := by
  have e : delta k = alt (rect k 0) := rfl
  rw [e]
  intro eq
  have h := self_coeff (rect k 0) rect_inj
  simp [eq] at h

end Schubert.Presentation
