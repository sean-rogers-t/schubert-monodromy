module

public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Localization in the scaled coordinates

Construct the height-one ring with its specified embedding, retaining
fraction witnesses. These witnesses control both derivations and
coefficient automorphisms on its image.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place.Scale

variable {B Ω : Type} [CommRing B] [Field Ω]

/-- A chart inside the given ambient field. The denominator in a
fraction witness must avoid T and map to a unit. -/
structure Chart (b : B →+* Ω) (T : B) (R : Type) [CommRing R] [Algebra R Ω] where
  j : B →+* R
  compat : ∀ a, algebraMap R Ω (j a) = b a
  uniformizer : Irreducible (j T)
  fractions : ∀ r : R, ∃ f g : B, ¬ T ∣ f ∧ IsUnit (j f) ∧ r * j f = j g

/-- Localization at a prime element of a UFD gives a DVR. The localized ring
remains a UFD and every irreducible generates its principal maximal ideal. -/
theorem dvr_at_prime_element [IsDomain B] [UniqueFactorizationMonoid B]
    {T : B} (hp : Prime T) (p : Ideal B) [p.IsPrime] (h : p = Ideal.span {T}) :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  let R := Localization.AtPrime p
  let π := algebraMap B R T
  have hn : π ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective R p.primeCompl_le_nonZeroDivisors)).mpr hp.ne_zero
  have hm : IsLocalRing.maximalIdeal R = Ideal.span {π} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p R]
    exact (congrArg (Ideal.map (algebraMap B R)) h).trans (by
      rw [Ideal.map_span, Set.image_singleton])
  have hi := IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π hn hm
  have assoc {x : R} (hx : Irreducible x) : Associated π x := by
    apply hi.associated_of_dvd hx
    rw [← Ideal.mem_span_singleton, ← hm]
    exact hx.not_isUnit
  exact IsDiscreteValuationRing.of_ufd_of_unique_irreducible ⟨π, hi⟩
    fun _ _ hx hy => (assoc hx).symm.trans (assoc hy)

/-- The scaled chart construction applies to a UFD in arbitrarily many variables. -/
theorem exists_chart [IsDomain B] [UniqueFactorizationMonoid B]
    (b : B →+* Ω) (hinj : Function.Injective b) (T : B) (hp : Prime T) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (_ : Algebra R Ω) (_ : Algebra (FractionRing R) Ω),
      IsScalarTower R (FractionRing R) Ω ∧ Nonempty (Chart b T R) := by
  let p : Ideal B := Ideal.span {T}
  have : p.IsPrime := Ideal.isPrime_span_singleton_of_prime hp
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R := dvr_at_prime_element hp p rfl
  let j := algebraMap B R
  have hu (s : p.primeCompl) : IsUnit (b s.val) := by
    apply isUnit_iff_ne_zero.mpr
    intro eq
    exact s.property ((hinj (eq.trans (map_zero b).symm)).symm ▸ p.zero_mem)
  let i : R →+* Ω := IsLocalization.lift hu
  let : Algebra R Ω := i.toAlgebra
  have compat (a : B) : algebraMap R Ω (j a) = b a :=
    DFunLike.congr_fun (IsLocalization.lift_comp (S := R) hu) a
  have inj : Function.Injective (algebraMap R Ω) := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq p.primeCompl _).mpr
    intro x y
    change j x = j y ↔ algebraMap R Ω (j x) = algebraMap R Ω (j y)
    exact ⟨congrArg _, fun h => congrArg j (hinj (by rwa [compat, compat] at h))⟩
  let l : FractionRing R →+* Ω := IsFractionRing.lift inj
  let : Algebra (FractionRing R) Ω := l.toAlgebra
  have tower : IsScalarTower R (FractionRing R) Ω :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap inj r).symm
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, tower,
    ⟨j, compat, ?_, ?_⟩⟩
  · apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p R]
    change Ideal.map j (Ideal.span {T}) = Ideal.span {j T}
    rw [Ideal.map_span, Set.image_singleton]
  · intro r
    obtain ⟨⟨g,f⟩,h⟩ := IsLocalization.surj p.primeCompl r
    exact ⟨f.val, g, fun d => f.property (Ideal.mem_span_singleton.mpr d),
      IsLocalization.map_units R f, h⟩

namespace Chart

variable {b : B →+* Ω} {T : B} {R : Type} [CommRing R] [Algebra R Ω]
    (C : Chart b T R)

include C

theorem range (a : B) : b a ∈ Set.range (algebraMap R Ω) :=
  ⟨C.j a, C.compat a⟩

theorem fix (τ : Ω →+* Ω) (hτ : ∀ a, τ (b a) = b a) (r : R) :
    τ (algebraMap R Ω r) = algebraMap R Ω r := by
  obtain ⟨f,g,_,hu,eq⟩ := C.fractions r
  have h (a : B) : τ (algebraMap R Ω (C.j a)) = algebraMap R Ω (C.j a) := by
    rw [C.compat, hτ]
  apply mul_right_cancel₀ (hu.map (algebraMap R Ω)).ne_zero
  rw [← h f, ← map_mul, h f, ← map_mul, eq, h]

theorem derivative {K : Type} [Field K] [Algebra K Ω] (D : Derivation K Ω Ω)
    (base : ∀ a, ∃ a', D (b a) = b a') (r : R) :
    D (algebraMap R Ω r) ∈ Set.range (algebraMap R Ω) := by
  obtain ⟨f,g,_,hu,eq⟩ := C.fractions r
  obtain ⟨u,hu'⟩ := hu.exists_right_inv
  obtain ⟨f',hf⟩ := base f
  obtain ⟨g',hg⟩ := base g
  have diff := congrArg D (congrArg (algebraMap R Ω) eq)
  rw [map_mul, C.compat, C.compat, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    hf, hg] at diff
  refine ⟨(C.j g' - r * C.j f') * u, ?_⟩
  rw [map_mul, map_sub, map_mul, C.compat, C.compat, ← diff, add_sub_cancel_left,
    ← C.compat f, mul_comm _ (D _), mul_assoc, ← map_mul, hu', map_one, mul_one]

end Chart
end ThreePlane.Place.Scale
