module

public import Schubert.Generation
public import Schubert.Independent
public import Schubert.SimpleFactor

@[expose] public section

/-!
# A detecting coordinate gives reducedness and rationality together

If P restricts to t times a nonzero scalar on a coordinate line through
the generic point, removing that one coordinate leaves algebraically
independent generators of the function field. No conclusion about
rationality is drawn by descending through a bundle of frames.
-/

namespace Schubert.Derivative
open MvPolynomial

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K] [DecidableEq σ]
  {z : σ → K}

theorem update_eq_line (z : σ → K) (j : σ) (t : K) :
    Function.update z j (z j + t) = z + t • Pi.single j 1 := by
  funext l
  by_cases h : l = j
  · subst l
    simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

theorem GenericDivisor.simple_rational [Infinite K] (prime : GenericDivisor k z)
    (P : MvPolynomial σ k) (j : σ) (c : K) (hc : c ≠ 0)
    (line : ∀ t : K, aeval (Function.update z j (z j + t)) P = t*c) :
    (∃ f : MvPolynomial σ k, (∀ p : MvPolynomial σ k, aeval z p = 0 ↔ f ∣ p) ∧
      f ∣ P ∧ ¬ f ^ 2 ∣ P) ∧
    AlgebraicIndependent k (fun l : {l // l ≠ j} => z l) ∧
    IntermediateField.adjoin k (Set.range (fun l : {l // l ≠ j} => z l)) = ⊤ := by
  obtain ⟨f,hf⟩ := prime.equation
  have test (t : K) : aeval (z + t • Pi.single j 1) P = t*c := by
    rw [← update_eq_line, line]
  refine ⟨⟨f,hf,SimpleFactor.simple_of_line hf hc test⟩, ?_,
    prime.adjoin_delete_eq_top j P c hc line⟩
  apply prime.independent_except j P
  · simpa using test 0
  · rw [line, one_mul]
    exact hc

end Schubert.Derivative
