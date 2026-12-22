module

public import Schubert.AlternantBasic

@[expose] public section

/-! # Complete symmetric functions as unrestricted alternant increments -/

noncomputable section
namespace Schubert.Alternant
open MvPolynomial Finset

variable {k t : ℕ}

/-- A weak composition, recording how many powers each column receives. -/
abbrev Incr (k t : ℕ) := {d : Fin k → ℕ // ∑ i, d i = t}

instance incrFintype (k t : ℕ) : Fintype (Incr k t) :=
  Fintype.ofEquiv (Sym (Fin k) t) (Sym.equivNatSumOfFintype (Fin k) t)

theorem hsymm_eq (k t : ℕ) :
    hsymm (Fin k) ℤ t = ∑ d : Incr k t, ∏ j, X j ^ d.val j := by
  unfold hsymm
  refine Fintype.sum_equiv (Sym.equivNatSumOfFintype (Fin k) t) _ _ fun d => ?_
  rw [Finset.prod_multiset_map_count]
  simp only [Sym.coe_equivNatSumOfFintype_apply_apply]
  refine Finset.prod_subset (subset_univ _) fun i _ hi => ?_
  rw [Multiset.mem_toFinset] at hi
  exact (congrArg (fun n => (X i : MvPolynomial (Fin k) ℤ) ^ n)
    (Multiset.count_eq_zero.mpr hi)).trans (pow_zero _)

theorem hsymm_perm (σ : Equiv.Perm (Fin k)) (t : ℕ) :
    hsymm (Fin k) ℤ t = ∑ d : Incr k t, ∏ j, X (σ j) ^ d.val j := by
  rw [← rename_hsymm (Fin k) ℤ t σ, hsymm_eq]
  simp only [map_sum, map_prod, map_pow, rename_X]

theorem prod_eq (b : Fin k → ℕ) :
    ∏ i, X i ^ b i = monomial (exp b) (1 : ℤ) := by
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem coeff_hsymm (b : Fin k → ℕ) (t : ℕ) :
    (hsymm (Fin k) ℤ t).coeff (exp b) = if ∑ j, b j = t then 1 else 0 := by
  rw [hsymm_eq, coeff_sum]
  simp only [prod_eq, coeff_monomial, exp, EmbeddingLike.apply_eq_iff_eq]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨b, h⟩ : Incr k t)]
    · simp
    · intro d _ hd
      exact ite_eq_right (fun e => hd (Subtype.ext e.symm))
    · simp
  next h =>
    refine Finset.sum_eq_zero fun d _ => ite_eq_right fun e => h ?_
    exact e.symm ▸ d.property

theorem alt_permute (b : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    alt (b ∘ σ) = (↑(↑(Equiv.Perm.sign σ) : ℤ)) * alt b :=
  Matrix.det_permute' σ (Matrix.of fun (i j : Fin k) => X i ^ b j)

theorem alt_swap (b : Fin k → ℕ) {i j : Fin k} (h : i ≠ j) :
    alt (b ∘ Equiv.swap i j) = -alt b := by
  rw [alt_permute, Equiv.Perm.sign_swap h]
  simp

/-- Before straightening, multiplication adds arbitrary increments to the
column exponents. The same polynomial occurs for each determinant permutation. -/
theorem alt_mul (b : Fin k → ℕ) (t : ℕ) :
    alt b * hsymm (Fin k) ℤ t = ∑ d : Incr k t, alt (b + d.val) := by
  simp only [alt, Matrix.det_apply', Matrix.of_apply, Pi.add_apply, pow_add,
    Finset.prod_mul_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset (Incr k t)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hsymm_perm σ t, Finset.mul_sum]
  simp only [mul_assoc]

end Schubert.Alternant
