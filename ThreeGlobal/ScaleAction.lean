module

public import ThreeGlobal.ScaleBase
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Coefficientwise action on E(T)

The lift of an F-automorphism fixes each scaled coordinate and hence the
whole image of the polynomial chart.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place.Scale

open MvPolynomial

/-- Extend an F-automorphism coefficientwise to E(T), fixing T and the scaled chart. -/
theorem lift_action (K ι F E : Type) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [Algebra (MvPolynomial ι K) F] [Algebra (MvPolynomial ι K) E]
    [IsScalarTower (MvPolynomial ι K) F E] (σ : E ≃ₐ[F] E) :
    ∃ τ : Omega E →+* Omega E,
      (∀ x : E, τ (algebraMap E (Omega E) x) = algebraMap E (Omega E) (σ x)) ∧
      τ (t E) = t E ∧ ∀ c, τ (b K ι E c) = b K ι E c := by
  let τ : Omega E ≃+* Omega E :=
    IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ.toRingEquiv)
  have hγ (x : E) : τ (algebraMap E (Omega E) x) = algebraMap E (Omega E) (σ x) := by
    unfold τ
    rw [IsScalarTower.algebraMap_apply E (Polynomial E) (Omega E),
      IsScalarTower.algebraMap_apply E (Polynomial E) (Omega E) (σ x),
      Polynomial.algebraMap_eq, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      Polynomial.mapEquiv_apply, Polynomial.map_C]
    rfl
  have ht : τ (t E) = t E := by
    unfold τ
    rw [t, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      Polynomial.mapEquiv_apply, Polynomial.map_X]
  refine ⟨τ.toRingHom, hγ, ht, fun c => ?_⟩
  change τ (b K ι E c) = b K ι E c
  have coord (j : Option ι) : τ (b K ι E (X j)) = b K ι E (X j) := by
    cases j with
    | none => rw [b_none, ht]
    | some j =>
      rw [b_some, map_mul, ht, hγ,
        IsScalarTower.algebraMap_apply (MvPolynomial ι K) F E, σ.commutes]
  induction c using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K E (Omega E), hγ,
      IsScalarTower.algebraMap_apply K F E, σ.commutes]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, hp, coord]

end ThreePlane.Place.Scale
