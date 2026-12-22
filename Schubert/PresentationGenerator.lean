module

public import Schubert.PresentationChern
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

@[expose] public section

/-! # Generators of the integral symmetric polynomial ring -/

noncomputable section
namespace Schubert.Presentation
open MvPolynomial Finset

variable {k : ℕ}

/-- Solve the total Chern class relation in the elementary direction. For
the r-th coefficient the term in Eᵣ has coefficient ±1, so the argument
does not require division by r. -/
theorem elementary_mem (A : Subring (Sym k)) (h : ∀ t ≤ k, H k t ∈ A)
    {r : ℕ} (hr : r ≤ k) : E k r ∈ A := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hz : r = 0
    · subst r
      have one : E k 0 = 1 := Subtype.ext (esymm_zero (Fin k) ℤ)
      rw [one]
      exact A.one_mem
    let f := fun i => (-1)^i * E k i * entries k r i
    have hm : ∑ i ∈ (range (k+1)).erase r, f i ∈ A := by
      apply A.sum_mem
      intro i hi
      have hne := (mem_erase.mp hi).1
      by_cases hle : i ≤ r
      · rw [show f i = (-1)^i * E k i * H k (r-i) by simp [f,entries,hle]]
        exact A.mul_mem (A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _)
          (ih i (by omega) (by omega))) (h _ (by omega))
      · simp [f,entries,hle,A.zero_mem]
    have eq := chern k (show 0 < r by omega)
    change ∑ i ∈ range (k+1), f i = 0 at eq
    rw [← add_sum_erase _ _ (show r ∈ range (k+1) by simp; omega)] at eq
    have hf : f r ∈ A := by
      rw [eq_neg_of_add_eq_zero_left eq]
      exact A.neg_mem hm
    have he : (-1)^r * f r = E k r := by
      have one : H k 0 = 1 := Subtype.ext (hsymm_zero _ _)
      simp only [f,entries,le_rfl,ite_true,Nat.sub_self,one,mul_one,← mul_assoc,
        ← mul_pow,show (-1 : Sym k) * -1 = 1 from
          (neg_mul_neg (1 : Sym k) 1).trans (one_mul _),one_pow,one_mul]
    rw [← he]
    exact A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _) hf

/-- Every subring containing the first k complete homogeneous functions already
contains all symmetric polynomials. Mathlib supplies generation by E₁,…,Eₖ. -/
theorem complete_generate (A : Subring (Sym k)) (h : ∀ t ≤ k, H k t ∈ A) : A = ⊤ := by
  apply A.eq_top_iff'.mpr
  intro p
  obtain ⟨q, rfl⟩ := (esymmAlgHom_fin_bijective ℤ k).2 p
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [esymmAlgHom,aeval_C]
    simp
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul]
    refine A.mul_mem hp ?_
    rw [esymmAlgHom,aeval_X]
    exact elementary_mem A h (show j.val+1 ≤ k from j.isLt)

end Schubert.Presentation
