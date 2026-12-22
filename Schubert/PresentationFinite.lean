module

public import Schubert.PresentationChern

@[expose] public section

/-!
# Finite integral presentation

The positive-degree Chern relation recovers each high complete function
as an integral combination of the preceding k complete functions. This
works already in the symmetric subring, before passing to a quotient.
-/

noncomputable section
namespace Schubert.Presentation
open MvPolynomial Finset

theorem E_zero (k : ℕ) : E k 0 = 1 := Subtype.ext (esymm_zero (Fin k) ℤ)

theorem recursion (k : ℕ) {r : ℕ} (hr : 0 < r) :
    H k r = -∑ i ∈ range k, (-1)^(i+1) * E k (i+1) * entries k r (i+1) := by
  have eq := chern k hr
  have e : entries k r 0 = H k r := by simp [entries]
  rw [sum_range_succ',pow_zero,E_zero,e,one_mul,one_mul,add_comm] at eq
  exact eq_neg_of_add_eq_zero_left eq

theorem high_of_block {k m : ℕ} (I : Ideal (Sym k))
    (start : ∀ t, m < t → t ≤ m+k → H k t ∈ I) (r : ℕ) (hr : m < r) :
    H k r ∈ I := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases le : r ≤ m+k
    · exact start r hr le
    rw [recursion k (by omega)]
    apply I.neg_mem
    apply I.sum_mem
    intro i hi
    apply I.mul_mem_left
    rw [mem_range] at hi
    rw [entries,ite_eq_left (show i+1 ≤ r by omega)]
    exact ih _ (by omega) (by omega)

theorem relations_finite (k m : ℕ) :
    relations k m = Ideal.span {p | ∃ t : ℕ, m < t ∧ t ≤ m+k ∧ p = H k t} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    refine high_of_block (k:=k) (m:=m) _ ?_ r hr
    exact fun t ht h => Ideal.subset_span ⟨t,ht,h,rfl⟩
  · apply Ideal.span_mono
    rintro _ ⟨t,ht,_,rfl⟩
    exact ⟨t,ht,rfl⟩

end Schubert.Presentation
