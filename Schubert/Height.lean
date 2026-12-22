module

public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Schubert.Derivative

@[expose] public section

/-!
# Coordinate fields of prime divisors

The kernel of evaluation into a field is prime. Height one makes that
kernel principal in the polynomial ring, so the field derivation result
applies without a chosen equation.
-/

namespace Schubert.Derivative

open MvPolynomial

/-- The coordinates describe the generic point of a prime divisor of
affine space, with `K` its field of rational functions. -/
structure GenericDivisor (k : Type*) [Field k] {K σ : Type*} [Field K] [Algebra k K]
    (coords : σ → K) : Prop where
  height : (RingHom.ker (aeval coords : MvPolynomial σ k →ₐ[k] K).toRingHom).height = 1
  generates : ∀ z : K, ∃ p q : MvPolynomial σ k,
    aeval coords q ≠ 0 ∧ z * aeval coords q = aeval coords p

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- The polynomial relations of a generic divisor have a single generator. -/
theorem GenericDivisor.equation {coords : σ → K} (h : GenericDivisor k coords) :
    ∃ f : MvPolynomial σ k, ∀ p : MvPolynomial σ k, aeval coords p = 0 ↔ f ∣ p := by
  let E : MvPolynomial σ k →ₐ[k] K := aeval coords
  have : (RingHom.ker E.toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hf⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    (p := RingHom.ker E.toRingHom) h.height
  refine ⟨f, fun p => ?_⟩
  change E.toRingHom p = 0 ↔ f ∣ p
  rw [← RingHom.mem_ker, hf, Ideal.mem_span_singleton]

/-- Every coordinate direction in the kernel of one linear functional
extends to a derivation of the divisor's function field. -/
theorem GenericDivisor.tangent {coords : σ → K} (h : GenericDivisor k coords) :
    ∃ L : (σ → K) →ₗ[K] K, ∀ d : σ → K, L d = 0 →
      ∃ D : Derivation k K K, ∀ i, D (coords i) = d i := by
  obtain ⟨f, hf⟩ := h.equation
  exact exists_tangent_functional coords f ((hf f).mpr (dvd_refl f))
    (fun p => (hf p).mp) h.generates

end Schubert.Derivative
