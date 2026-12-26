module

public import ThreeBridge.AffinePoint
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Reassembling integrality from the finite divisors

Over a Noetherian UFD, a prime factor of a reduced denominator detects
a pole on the corresponding principal divisor. We apply this test to
the coefficients of a minimal polynomial over the fraction field.
Algebraicity is explicit because a field has no height-one primes.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open Polynomial

universe u v w

variable (A : Type u) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [IsNoetherianRing A] {F : Type v} [Field F] [Algebra A F] [IsFractionRing A F]

open IsFractionRing in
/-- A rational function belonging to the local ring of every height-one prime
has no prime factor in its reduced denominator. -/
theorem integer_of_height_one (c : F)
    (h : ∀ p : PrimeSpectrum A, p.asIdeal.height = 1 →
      ∃ (R : Type u) (_ : CommRing R) (_ : Algebra A R) (_ : Algebra R F),
        IsLocalization.AtPrime R p.asIdeal ∧ IsScalarTower A R F ∧
          c ∈ Set.range (algebraMap R F)) :
    c ∈ Set.range (algebraMap A F) := by
  apply isInteger_of_isUnit_den
  by_contra hden
  obtain ⟨q, hq, hd⟩ := WfDvdMonoid.exists_irreducible_factor hden
    (mem_nonZeroDivisors_iff_ne_zero.mp (den A c).property)
  let p : PrimeSpectrum A := ⟨Ideal.span {q}, Ideal.isPrime_span_singleton_of_prime hq.prime⟩
  have : p.asIdeal.IsPrime := p.isPrime
  have hp : p.asIdeal.height = 1 := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hq.ne_zero) hq.not_isUnit
  obtain ⟨R, _, _, _, hloc, ht, y, hy⟩ := h p hp
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R p.asIdeal
  have : IsFractionRing R F :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.asIdeal.primeCompl R F
  have hn : y * algebraMap A R (den A c) = algebraMap A R (num A c) := by
    apply IsFractionRing.injective R F
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact num_mul_den_eq_num_iff_eq.mpr rfl
  apply hq.not_isUnit
  apply num_den_reduced A c _ hd
  apply Ideal.mem_span_singleton.mp
  change num A c ∈ p.asIdeal
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff R p.asIdeal, ← hn]
  exact Ideal.mul_mem_left _ _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff R p.asIdeal _).mpr
    (Ideal.mem_span_singleton.mpr hd))

variable {E : Type w} [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E]

/-- An algebraic element integral at every height-one prime of a Noetherian
UFD is integral over the base. Any compatible model of each localization
can be used, including the stalk of the affine scheme. -/
theorem integral_of_height_one {z : E} (hz : IsIntegral F z)
    (h : ∀ p : PrimeSpectrum A, p.asIdeal.height = 1 →
      ∃ (R : Type u) (_ : CommRing R) (_ : Algebra A R) (_ : Algebra R F) (_ : Algebra R E),
        IsLocalization.AtPrime R p.asIdeal ∧ IsScalarTower A R F ∧
          IsScalarTower R F E ∧ IsIntegral R z) : IsIntegral A z := by
  have lift : minpoly F z ∈ lifts (algebraMap A F) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    apply integer_of_height_one A
    intro p hp
    obtain ⟨R, _, _, _, _, hloc, ht, ht', hint⟩ := h p hp
    have : IsDomain R := IsLocalization.isDomain_of_atPrime R p.asIdeal
    have : IsFractionRing R F :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.asIdeal.primeCompl R F
    have : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R
      p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors
    refine ⟨R, inferInstance, inferInstance, inferInstance, hloc, ht, (minpoly R z).coeff n, ?_⟩
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hint, coeff_map]
  obtain ⟨q, hq⟩ := (mem_lifts _).mp lift
  refine ⟨q, monic_of_injective (IsFractionRing.injective A F) ?_, ?_⟩
  · rw [hq]
    exact minpoly.monic hz
  · change aeval z q = 0
    rw [← aeval_map_algebraMap F, hq]
    exact minpoly.aeval F z

open AlgebraicGeometry CategoryTheory ThreePlane.Trait

/-- The stalk version uses the prescribed geometric generic point to
identify the map from the coordinate ring through the stalk. -/
theorem integral_of_height_one_stalk {F E : Type u} [Field F] [Field E]
    [Algebra A F] [IsFractionRing A F] [Algebra A E] [Algebra F E] [IsScalarTower A F E]
    {z : E} (hz : IsIntegral F z)
    (h : ∀ b : Spec ↧A, b.asIdeal.height = 1 →
      letI : b.asIdeal.IsPrime := (show PrimeSpectrum A from b).isPrime
      ∀ [Algebra A (Ring b)] [IsLocalization.AtPrime (Ring b) b.asIdeal]
        [Algebra (Ring b) F] [Algebra (Ring b) E] [IsFractionRing (Ring b) F]
        [IsScalarTower A (Ring b) F] [IsScalarTower A (Ring b) E] [IsScalarTower (Ring b) F E],
        point b E = Spec.map (CommRingCat.ofHom (algebraMap A E)) →
          IsIntegral (Ring b) z) : IsIntegral A z := by
  apply integral_of_height_one A hz
  intro p hp
  let b : Spec ↧A := p
  let : Algebra A (Ring b) := StructureSheaf.stalkAlgebra A p
  have hl : IsLocalization.AtPrime (Ring b) p.asIdeal := StructureSheaf.IsLocalization.to_stalk A p
  obtain ⟨_, _, hf, ht, he⟩ := affine_generic F E b
  have he' := he
  unfold point at he
  rw [Spec.fromSpecStalk_eq'] at he
  change Spec.map (CommRingCat.ofHom (algebraMap (Ring b) E)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (Ring b))) = _ at he
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Spec.map_inj] at he
  have hc : (algebraMap (Ring b) E).comp (algebraMap A (Ring b)) = algebraMap A E :=
    congrArg CommRingCat.Hom.hom he
  have : IsScalarTower A (Ring b) E := IsScalarTower.of_algebraMap_eq' hc.symm
  have htF : IsScalarTower A (Ring b) F := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    apply (algebraMap F E).injective
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  exact ⟨Ring b, inferInstance, inferInstance, inferInstance, inferInstance, hl, htF, ht,
    h b hp he'⟩

end ThreePlane.Place
