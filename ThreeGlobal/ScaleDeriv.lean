module

public import ThreeGlobal.ScaleBase
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Schubert.Derivative
import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Rescaling the coordinate partials

Differentiate the coefficients of polynomials in T, extend by the quotient
rule to E(T), and divide the derivation by T. On the polynomial chart in
T and the Yᵢ = T xᵢ, the result is ordinary differentiation in Yᵢ.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place.Scale

open MvPolynomial

variable {K ι E : Type} [Field K] [Field E] [Algebra K E]

private theorem on_fractions {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
    (d : Derivation K A A) :
    ∃ D : Derivation K (FractionRing A) (FractionRing A),
      ∀ p, D (algebraMap A (FractionRing A) p) = algebraMap A (FractionRing A) (d p) := by
  let u := IsScalarTower.toAlgHom K A (FractionRing A)
  have inj : Function.Injective u := IsFractionRing.injective A (FractionRing A)
  let g := u.toLinearMap.comp d.toLinearMap
  apply Schubert.Derivative.extend_to_field u g
  · intro p q
    change u (d (p * q)) = u p * u (d q) + u q * u (d p)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  · intro r
    change u (d _) = 0
    rw [Derivation.map_algebraMap, map_zero]
  · intro p hp
    rw [(map_eq_zero_iff u inj).mp hp, map_zero]
  · intro z
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective A z
    have ne : u q ≠ 0 := (map_ne_zero_iff u inj).mpr (nonZeroDivisors.ne_zero hq)
    exact ⟨p, q, ne, div_mul_cancel₀ _ ne⟩

private theorem scaled (d : Derivation K E E) :
    ∃ δ : Derivation K (Omega E) (Omega E), δ (t E) = 0 ∧
      ∀ y, δ (algebraMap E (Omega E) y) = (t E)⁻¹ * algebraMap E (Omega E) (d y) := by
  let P : Derivation K (Polynomial E) (Polynomial E) :=
    PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs
  have PX : P Polynomial.X = 0 := by simp [P]
  have PC (y : E) : P (Polynomial.C y) = Polynomial.C (d y) := by simp [P]
  obtain ⟨D, hD⟩ := on_fractions P
  refine ⟨(t E)⁻¹ • D, ?_, fun y => ?_⟩
  · rw [smul_apply, t, hD, PX, map_zero, smul_zero]
  · rw [smul_apply, smul_eq_mul,
      IsScalarTower.algebraMap_apply E (Polynomial E) (Omega E),
      IsScalarTower.algebraMap_apply E (Polynomial E) (Omega E) (d y),
      Polynomial.algebraMap_eq, hD, PC]

variable [Algebra (MvPolynomial ι K) E]

/-- The scaled derivations kill T and preserve the image of the scaled
polynomial chart, where they agree with the partials in the Y variables. -/
theorem scaled_derivations (D : ι → Derivation K E E)
    (hd : ∀ i (p : MvPolynomial ι K), D i (algebraMap (MvPolynomial ι K) E p) =
      algebraMap (MvPolynomial ι K) E (pderiv i p)) :
    ∃ δ : ι → Derivation K (Omega E) (Omega E),
      (∀ i, δ i (t E) = 0) ∧
      (∀ i y, δ i (algebraMap E (Omega E) y) =
        (t E)⁻¹ * algebraMap E (Omega E) (D i y)) ∧
      ∀ i a, δ i (b K ι E a) = b K ι E (pderiv (some i) a) := by
  choose δ ht hγ using fun i => scaled (D i)
  refine ⟨δ, ht, hγ, fun i a => ?_⟩
  have coord (j : Option ι) :
      δ i (b K ι E (X j)) = b K ι E (pderiv (some i) (X j)) := by
    cases j with
    | none => rw [b_none, ht, pderiv_X_of_ne (by simp), map_zero]
    | some j =>
      rw [b_some, Derivation.leibniz, ht, smul_zero, add_zero, smul_eq_mul, hγ,
        mul_inv_cancel_left₀ (t_ne_zero E), hd]
      obtain rfl | h := eq_or_ne j i
      · rw [pderiv_X_self, pderiv_X_self, map_one, map_one, map_one]
      · rw [pderiv_X_of_ne h, pderiv_X_of_ne (by simpa using h), map_zero, map_zero, map_zero]
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap,
      Derivation.map_algebraMap, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, coord,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

end ThreePlane.Place.Scale
