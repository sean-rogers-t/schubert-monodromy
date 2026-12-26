module

public import ThreeGlobal.ScaleChart
public import ThreeGlobal.ScaleInject
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Separation by the minimal polynomial

The field of the scaled chart is the fraction field of A[T]. For y integral
over A its minimal polynomial remains irreducible over this field. If y is
T times an element integral over the scaled chart's local ring, the constant
term must lie in the parameter ideal. This argument works with arbitrary
fields E containing A and uses the full normalization.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place.Scale

open Polynomial

/-- Extending the base by an independent variable preserves the minimal polynomial.
Use the bivariate swap to exchange the coefficient variable with the root variable,
then pass to the fraction field by Gauss's lemma. -/
private theorem minpoly_indeterminate
    {A E H Ω : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsIntegrallyClosed (Polynomial A)] [Field E] [Field H] [Field Ω]
    [Algebra A E] [Algebra (Polynomial A) H] [IsFractionRing (Polynomial A) H]
    [Algebra E Ω] [Algebra H Ω]
    (hinj : Function.Injective (algebraMap A E))
    (hC : (algebraMap H Ω).comp ((algebraMap (Polynomial A) H).comp C) =
      (algebraMap E Ω).comp (algebraMap A E))
    (y : E) (hy : IsIntegral A y) :
    ((minpoly A y).map C).map (algebraMap (Polynomial A) H) =
      minpoly H (algebraMap E Ω y) := by
  have : Module.IsTorsionFree A E := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hp : Prime ((minpoly A y).map C) := by
    rw [← Bivariate.swap_C, MulEquiv.prime_iff, prime_C_iff]
    exact minpoly.prime_of_isIntegrallyClosed hy
  apply minpoly.eq_of_irreducible_of_monic
  · exact (((minpoly.monic hy).map C).irreducible_iff_irreducible_map_fraction_map).mp
      hp.irreducible
  · rw [map_map, aeval_def, eval₂_map, hC, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  · exact ((minpoly.monic hy).map _).map _

/-- The constant term of the minimal polynomial over H of an integral
multiple of a base parameter is divisible by that parameter in R. -/
private theorem constant_scaled
    {R H Ω : Type} [CommRing R] [Field H] [Field Ω]
    [Algebra R H] [IsFractionRing R H] [Algebra R Ω] [Algebra H Ω]
    [IsScalarTower R H Ω] [IsIntegrallyClosed R]
    (r : R) (hr : r ≠ 0) (a : Ω) (ha : IsIntegral R a) :
    ∃ c : R, (minpoly H (algebraMap R Ω r * a)).coeff 0 = algebraMap R H (r * c) := by
  have : IsDomain R := Function.Injective.isDomain _ (IsFractionRing.injective R H)
  have : Module.IsTorsionFree R Ω := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    rw [IsScalarTower.algebraMap_eq R H Ω]
    exact (algebraMap H Ω).injective.comp (IsFractionRing.injective R H)
  have hd : r ∣ r ^ (minpoly R a).natDegree := dvd_pow_self _ (minpoly.natDegree_pos ha).ne'
  obtain ⟨d, hd⟩ := hd
  refine ⟨(minpoly R a).coeff 0 * d, ?_⟩
  rw [← Algebra.smul_def, minpoly.isIntegrallyClosed_eq_field_fractions' H (ha.smul r),
    coeff_map, IsIntegrallyClosed.minpoly_smul hr ha, coeff_scaleRoots, Nat.sub_zero, hd,
    mul_left_comm]

/-- Suppose D lies inside the chart's fraction field and contains the image
of the scaled coordinates. The chart's fraction field is also that of D. -/
private theorem chart_fraction
    {B D R H Ω : Type} [CommRing B] [CommRing D] [CommRing R] [Field H] [Field Ω]
    [Algebra R H] [IsFractionRing R H] [Algebra R Ω] [Algebra H Ω]
    [IsScalarTower R H Ω] {j : B →+* Ω} {u : B} (chart : Chart j u R)
    (f : D →+* Ω) (hinj : Function.Injective f)
    (hin : ∀ p, f p ∈ Set.range (algebraMap H Ω))
    (hout : ∀ p, j p ∈ Set.range f) :
    ∃ _ : Algebra D H, IsFractionRing D H ∧ (algebraMap H Ω).comp (algebraMap D H) = f := by
  have hi := (algebraMap H Ω).injective
  let i := algebraMap H Ω
  let l := i.rangeRestrictFieldEquiv.symm.toRingHom.comp (f.codRestrict i.fieldRange hin)
  let : Algebra D H := l.toAlgebra
  have eq : (algebraMap H Ω).comp (algebraMap D H) = f := RingHom.ext fun x =>
    i.rangeRestrictFieldEquiv_apply_symm_apply (f.codRestrict i.fieldRange hin x)
  have : FaithfulSMul D H := (faithfulSMul_iff_algebraMap_injective _ _).mpr <|
    i.rangeRestrictFieldEquiv.symm.injective.comp (RingHom.injective_codRestrict.mpr hinj)
  have frac (r : R) : ∃ x y : D,
      algebraMap R H r = algebraMap D H x / algebraMap D H y := by
    obtain ⟨p,q,_,hu,h⟩ := chart.fractions r
    obtain ⟨x,hx⟩ := hout q
    obtain ⟨y,hy⟩ := hout p
    refine ⟨x,y,hi ?_⟩
    rw [← IsScalarTower.algebraMap_apply R H Ω, map_div₀,
      ← RingHom.comp_apply, ← RingHom.comp_apply, eq, hx, hy, ← chart.compat, ← chart.compat]
    apply (eq_div_iff (hu.map (algebraMap R Ω)).ne_zero).mpr
    rw [← map_mul, h]
  refine ⟨inferInstance, IsFractionRing.of_field D H ?_, eq⟩
  intro z
  obtain ⟨r,s,_,hz⟩ := IsFractionRing.div_surjective R z
  obtain ⟨x,y,hx⟩ := frac r
  obtain ⟨u,v,hu⟩ := frac s
  exact ⟨x * v, y * u, by rw [← hz, hx, hu, div_div_div_eq, map_mul, map_mul]⟩

variable (K ι E R H : Type) [Field K] [Field E] [Algebra K E]
    [Algebra (MvPolynomial ι K) E] [IsScalarTower K (MvPolynomial ι K) E]
    [CommRing R] [Field H] [Algebra R H] [IsFractionRing R H]
    [Algebra R (Omega E)] [Algebra H (Omega E)] [IsScalarTower R H (Omega E)]

/-- View the scaled chart's fraction field H as the fraction field of A[T].
The original coordinates belong to H because a power of T clears each one. -/
private theorem polynomial_chart_fraction
    (chart : Chart (b K ι E).toRingHom (MvPolynomial.X none) R)
    (hinj : Function.Injective (algebraMap (MvPolynomial ι K) E)) :
    ∃ _ : Algebra (Polynomial (MvPolynomial ι K)) H,
      IsFractionRing (Polynomial (MvPolynomial ι K)) H ∧
      (algebraMap H (Omega E)).comp ((algebraMap (Polynomial (MvPolynomial ι K)) H).comp C) =
        (algebraMap E (Omega E)).comp (algebraMap (MvPolynomial ι K) E) := by
  let A := MvPolynomial ι K
  obtain ⟨φ, hφ, hC, hX, hout⟩ := polynomial_model K ι E hinj
  have hb (p) : algebraMap H (Omega E) (algebraMap R H (chart.j p)) = b K ι E p :=
    (IsScalarTower.algebraMap_apply R H (Omega E) _).symm.trans (chart.compat _)
  have ht : algebraMap H (Omega E) (algebraMap R H (chart.j (MvPolynomial.X none))) = t E :=
    (hb _).trans (b_none K ι E)
  have hin (p : Polynomial A) : φ p ∈ Set.range (algebraMap H (Omega E)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨x,hx⟩ := hp
      obtain ⟨y,hy⟩ := hq
      exact ⟨x+y, by rw [map_add, map_add, hx, hy]⟩
    | monomial n c =>
      obtain ⟨m,f,hf⟩ := b_clear K ι E c
      let v := algebraMap R H (chart.j (MvPolynomial.X none))
      refine ⟨algebraMap R H (chart.j f) / v ^ m * v ^ n, ?_⟩
      unfold v
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_div₀, map_pow, map_pow, hb, ht, ← hf,
        mul_div_cancel_left₀ _ (pow_ne_zero m (t_ne_zero E)), map_mul, map_pow, hX, hC]
  obtain ⟨alg, frac, eq⟩ := chart_fraction chart φ hφ hin hout
  refine ⟨alg, frac, ?_⟩
  rw [← RingHom.comp_assoc, eq]
  exact RingHom.ext hC

variable [IsIntegrallyClosed R]

include H in
/-- Separation in the full normalization, with no Galois or finiteness hypothesis.
The constant coefficient over the original chart becomes divisible by the
parameter in the local ring. Polynomial separation makes that coefficient zero. -/
theorem separation_minpoly (chart : Chart (b K ι E).toRingHom (MvPolynomial.X none) R)
    (hinj : Function.Injective (algebraMap (MvPolynomial ι K) E))
    (y : E) (hy : IsIntegral (MvPolynomial ι K) y)
    (div : ∃ a : Omega E, IsIntegral R a ∧ algebraMap E (Omega E) y = t E * a) :
    y = 0 := by
  obtain ⟨alg, frac, hC⟩ := polynomial_chart_fraction K ι E R H chart hinj
  have hmin := minpoly_indeterminate hinj hC y hy
  obtain ⟨a, ha, e⟩ := div
  let r := chart.j (MvPolynomial.X none)
  have ht : algebraMap R (Omega E) r = t E :=
    (chart.compat _).trans (b_none K ι E)
  have hr : r ≠ 0 := chart.uniformizer.ne_zero
  obtain ⟨c, hc⟩ := constant_scaled (H := H) r hr a ha
  rw [ht, ← e, ← hmin, coeff_map, coeff_map] at hc
  let d := (minpoly (MvPolynomial ι K) y).coeff 0
  have hcoeff : algebraMap E (Omega E) (algebraMap (MvPolynomial ι K) E d) =
      t E * algebraMap R (Omega E) c := by
    rw [← RingHom.comp_apply, ← hC, RingHom.comp_apply, RingHom.comp_apply,
      hc, ← IsScalarTower.algebraMap_apply, map_mul, ht]
  obtain ⟨f,g,hf,_,eq⟩ := chart.fractions c
  have hd : d = 0 := by
    apply b_separation K ι E hinj d f g hf
    change _ * (b K ι E).toRingHom f = _ * (b K ι E).toRingHom g
    rw [hcoeff, mul_assoc, ← chart.compat, ← map_mul, eq, chart.compat]
  have hdvd := irreducible_X.dvd_symm (minpoly.irreducible hy) (X_dvd_iff.mpr hd)
  simpa only [aeval_X] using aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval _ y)

end ThreePlane.Place.Scale
