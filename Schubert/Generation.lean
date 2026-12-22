module

public import Schubert.Height
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

/-!
# Generating a divisor's function field after deleting one coordinate

If the equation restricts to a nonconstant linear polynomial along one
coordinate line, evaluations with that coordinate set to zero and one
recover the missing value rationally. All the other coordinates therefore
generate the function field.
-/

namespace Schubert.Derivative

open MvPolynomial

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

private theorem eval_mem (F : IntermediateField k K) {a : σ → K}
    (ha : ∀ i, a i ∈ F) (P : MvPolynomial σ k) : aeval a P ∈ F := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C]
    exact F.algebraMap_mem r
  | add p q hp hq =>
    rw [map_add]
    exact F.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact F.mul_mem hp (ha i)

variable [DecidableEq σ] {q : σ → K}

/-- The difference of the two evaluations is the nonzero slope. The
negative of the first evaluation divided by that slope recovers `q j`. -/
theorem recover_coordinate (j : σ) (P : MvPolynomial σ k) (c : K) (hc : c ≠ 0)
    (line : ∀ t : K, aeval (Function.update q j (q j + t)) P = t * c) :
    aeval (Function.update q j 1) P - aeval (Function.update q j 0) P = c ∧
      q j = -aeval (Function.update q j 0) P / c := by
  have hzero := line (-q j)
  rw [add_neg_cancel] at hzero
  have hone := line (1 - q j)
  rw [add_comm (q j), sub_add_cancel] at hone
  constructor
  · rw [hone, hzero, ← sub_mul, sub_neg_eq_add, sub_add_cancel, one_mul]
  · rw [hzero, neg_mul, neg_neg, mul_div_cancel_right₀ _ hc]

/-- Deleting a coordinate with a simple linear restriction leaves a set
of field generators. -/
theorem GenericDivisor.adjoin_delete_eq_top (prime : GenericDivisor k q)
    (j : σ) (P : MvPolynomial σ k) (c : K) (hc : c ≠ 0)
    (line : ∀ t : K, aeval (Function.update q j (q j + t)) P = t * c) :
    IntermediateField.adjoin k (Set.range (fun i : {i // i ≠ j} => q i)) = ⊤ := by
  let F := IntermediateField.adjoin k (Set.range (fun i : {i // i ≠ j} => q i))
  have other (i : σ) (hi : i ≠ j) : q i ∈ F :=
    IntermediateField.subset_adjoin k _ ⟨⟨i, hi⟩, rfl⟩
  have evalAt (a : K) (ha : a ∈ F) : aeval (Function.update q j a) P ∈ F := by
    apply eval_mem
    intro i
    by_cases hi : i = j
    · rw [hi, Function.update_self]
      exact ha
    · rw [Function.update_of_ne hi]
      exact other i hi
  obtain ⟨slope, recover⟩ := recover_coordinate j P c hc line
  have hzero := evalAt 0 F.zero_mem
  have hcm : c ∈ F := by
    rw [← slope]
    exact F.sub_mem (evalAt 1 F.one_mem) hzero
  have all (i : σ) : q i ∈ F := by
    by_cases hi : i = j
    · rw [hi, recover]
      exact F.div_mem (F.neg_mem hzero) hcm
    · exact other i hi
  apply top_unique
  intro z _
  obtain ⟨p, s, hs, hz⟩ := prime.generates z
  rw [(eq_div_iff hs).mpr hz]
  exact F.div_mem (eval_mem F all p) (eval_mem F all s)

end Schubert.Derivative
