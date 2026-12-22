module

public import Schubert.AlternantPieri

@[expose] public section

/-! # Coefficient extraction on alternating determinants -/

noncomputable section
namespace Schubert.Alternant
open MvPolynomial Finset

variable {k : ℕ} {x y : Fin k → ℕ}

/-- A nonidentity determinant term cannot contribute at a strictly
decreasing target. This includes both the empty and one-row cases. -/
theorem order_rigid (hx : StrictAnti x) (hy : StrictAnti y) (σ : Equiv.Perm (Fin k))
    (e : y = x ∘ σ) : σ = 1 := by
  have hσ : StrictMono σ := fun i j h => by
    have h' := hy h
    rw [e] at h'
    exact (hx.lt_iff_gt).mp h'
  exact Equiv.ext fun i => congrFun hσ.eq_id i

theorem prod_permuted (b : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    (∏ i, X (σ i) ^ b i : MvPolynomial (Fin k) ℤ) =
      monomial (exp (b ∘ σ.symm)) 1 := by
  rw [← prod_eq, ← Equiv.prod_comp σ (fun i => X i ^ (b ∘ σ.symm) i)]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- The alternating basis is dual to extraction at descending weights. -/
theorem coeff_alt (hx : Antitone x) (hy : Antitone y) :
    (alt (weight x)).coeff (exp (weight y)) = if y = x then 1 else 0 := by
  simp only [alt, Matrix.det_apply, Matrix.of_apply, prod_permuted, coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply,
    coeff_monomial,exp,EmbeddingLike.apply_eq_iff_eq]
  rw [Fintype.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · have h1 : (1 : Equiv.Perm (Fin k)).symm = Equiv.refl _ := rfl
    simp [h1, weight_injective.eq_iff]
  · intro σ hσ
    have hne : weight y ≠ weight x ∘ σ.symm := fun e => hσ (by
      have he := order_rigid (weight_strict hx) (weight_strict hy) σ.symm e
      exact congrArg Equiv.symm he)
    simp [hne]

/-- Normalization on the top monomial, before imposing any relations. -/
theorem integral_top (m : ℕ) :
    integral m (∏ i : Fin k, X i ^ m) = 1 := by
  have e : delta k * (∏ i : Fin k, X i ^ m) = alt (weight (fun _ => m)) := by
    simp only [delta,alt,Matrix.det_apply',Matrix.of_apply,weight,Pi.zero_apply,zero_add,sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [← Equiv.prod_comp σ (fun i => (X i : MvPolynomial (Fin k) ℤ) ^ m)]
    simp only [pow_add,prod_mul_distrib]
    rw [mul_assoc, mul_comm (∏ i, X (σ i) ^ m)]
  rw [integral,e,coeff_alt (antitone_const) (antitone_const),ite_eq_left rfl]

end Schubert.Alternant
