module

public import ThreeGlobal.ScaleChart
public import ThreeGlobal.ScaleOrbit
public import ThreeGlobal.ScaleAction
public import ThreeGlobal.ScalePoles
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Separation by the full normalization at infinity

On the entire integral closure, divisibility by T is preserved under
all coefficient automorphisms. The same claim for the localization at
one prolongation would not suffice.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place.Scale

open MvPolynomial

variable (K ι F E R H : Type) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [Algebra (MvPolynomial ι K) F] [Algebra (MvPolynomial ι K) E]
    [IsScalarTower (MvPolynomial ι K) F E] [IsScalarTower K (MvPolynomial ι K) E]
    [IsFractionRing (MvPolynomial ι K) F] [IsGalois F E]
    [CommRing R] [Field H] [Algebra R H] [IsFractionRing R H]
    [Algebra R (Omega E)] [Algebra H (Omega E)] [IsScalarTower R H (Omega E)]
    [IsIntegrallyClosed R]

include F H in
/-- No nonzero element integral on the affine chart can vanish along
the parameter in the full normalization of the scaled chart. -/
theorem separation (chart : Chart (b K ι E).toRingHom (X none) R)
    (hinj : Function.Injective (algebraMap (MvPolynomial ι K) E))
    (y : E) (hy : IsIntegral (MvPolynomial ι K) y)
    (div : ∃ a : Omega E, IsIntegral R a ∧ algebraMap E (Omega E) y = t E * a) :
    y = 0 := by
  by_contra ne
  let P (x : E) := ∃ a : Omega E, IsIntegral R a ∧ algebraMap E (Omega E) x = t E * a
  have ht : IsIntegral R (t E) := by
    rw [← b_none K ι E]
    obtain ⟨u, hu⟩ := chart.range (X none)
    exact hu ▸ (isIntegral_algebraMap (R := R) (A := Omega E) (x := u))
  have mul (x x' : E) (h : P x) (h' : P x') : P (x * x') := by
    obtain ⟨a, ha, e⟩ := h
    obtain ⟨a', ha', e'⟩ := h'
    exact ⟨a * (t E * a'), ha.mul (ht.mul ha'), by rw [map_mul, e, e', mul_assoc]⟩
  have act (σ : E ≃ₐ[F] E) : P (σ y) := by
    obtain ⟨τ, hγ, ht', hb⟩ := lift_action K ι F E σ
    let φ : Omega E →ₐ[R] Omega E := { τ with commutes' := chart.fix τ hb }
    obtain ⟨a, ha, e⟩ := div
    refine ⟨τ a, ha.map φ, ?_⟩
    rw [← hγ, e, map_mul, ht']
  obtain ⟨c, hc, a, ha, e⟩ := orbit_witness (MvPolynomial ι K) F P mul y hy ne act
  obtain ⟨r, hr⟩ := normalized_quotient K ι E R H chart.range c a ha e
  obtain ⟨f, g, hf, _, eq⟩ := chart.fractions r
  apply hc
  apply b_separation K ι E hinj c f g hf
  change _ * (b K ι E).toRingHom f = _ * (b K ι E).toRingHom g
  rw [e, ← hr, mul_assoc, ← chart.compat, ← map_mul, eq, chart.compat]

end ThreePlane.Place.Scale
