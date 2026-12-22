module

public import Schubert.Height
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-!
# The generic point in an affine chart

For a prime ideal `P`, take the fraction field of the coordinate ring.
The images of the coordinate functions satisfy exactly the relations in
`P` and generate that field by fractions. At height one this constructs
the data needed by `GenericDivisor.tangent`.
-/

namespace Schubert.Derivative

open MvPolynomial

variable {k σ : Type*} [Field k] (P : Ideal (MvPolynomial σ k))

/-- The images of the variables in the total quotient ring of the chart. -/
noncomputable def genericCoords : σ → FractionRing (MvPolynomial σ k ⧸ P) :=
  fun i => algebraMap _ _ (Ideal.Quotient.mk P (X i))

/-- Polynomial evaluation at these coordinates is quotient followed by
the canonical map to the total quotient ring. -/
theorem aeval_genericCoords (p : MvPolynomial σ k) :
    aeval (genericCoords P) p =
      algebraMap _ (FractionRing (MvPolynomial σ k ⧸ P)) (Ideal.Quotient.mk P p) := by
  let E := (IsScalarTower.toAlgHom k (MvPolynomial σ k ⧸ P)
    (FractionRing (MvPolynomial σ k ⧸ P))).comp (Ideal.Quotient.mkₐ k P)
  exact DFunLike.congr_fun (aeval_unique E).symm p

/-- Inverting the non-zero-divisors creates no new polynomial relations. -/
theorem ker_genericCoords :
    RingHom.ker (aeval (genericCoords P) :
      MvPolynomial σ k →ₐ[k] FractionRing (MvPolynomial σ k ⧸ P)).toRingHom = P := by
  ext p
  rw [RingHom.mem_ker]
  change aeval (genericCoords P) p = 0 ↔ p ∈ P
  rw [aeval_genericCoords, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

variable [P.IsPrime]

/-- A fraction in the function field has polynomial representatives for
its numerator and denominator, with nonzero denominator at the generic point. -/
theorem generates_genericCoords (z : FractionRing (MvPolynomial σ k ⧸ P)) :
    ∃ p q : MvPolynomial σ k, aeval (genericCoords P) q ≠ 0 ∧
      z * aeval (genericCoords P) q = aeval (genericCoords P) p := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, h⟩ :=
    IsLocalization.surj (nonZeroDivisors (MvPolynomial σ k ⧸ P)) z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨p, q, ?_⟩
  rw [aeval_genericCoords, aeval_genericCoords]
  exact ⟨IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb, h⟩

/-- The canonical coordinates of any height-one prime give a generic divisor. -/
theorem genericPoint (hP : P.height = 1) : GenericDivisor k (genericCoords P) where
  height := by rw [ker_genericCoords, hP]
  generates := generates_genericCoords P

end Schubert.Derivative
