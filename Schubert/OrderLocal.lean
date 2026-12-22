module

public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

/-!
# Derivative tests in the local ring of the slice

Take the quotient by the slice equations and localize at the kernel of
evaluation on the quotient. Membership in an extended ideal amounts to
membership modulo the equations after multiplication by a denominator
nonzero at the point. This also detects divisibility and the square of
the maximal ideal when the quotient has zero divisors.
-/

noncomputable section
namespace Schubert.Jet

variable {A K : Type*} [CommRing A] [Field K] (E : A →+* K) (I : Ideal A)
  (hI : I ≤ RingHom.ker E)

/-- The prime ideal of the evaluation point in the quotient. -/
def pointIdeal : Ideal (A ⧸ I) :=
  RingHom.ker (Ideal.Quotient.lift I E (fun _ h => hI h))

instance pointIdeal_isPrime : (pointIdeal E I hI).IsPrime := RingHom.ker_isPrime _

/-- The local ring of the slice at the evaluation point. -/
abbrev LocalRingAt := Localization.AtPrime (pointIdeal E I hI)

/-- Pass to the quotient and then to its local ring at the point. -/
def localMap : A →+* LocalRingAt E I hI :=
  (algebraMap (A ⧸ I) (LocalRingAt E I hI)).comp (Ideal.Quotient.mk I)

theorem local_isUnit_iff (u : A) : IsUnit (localMap E I hI u) ↔ E u ≠ 0 := by
  rw [localMap, RingHom.comp_apply, IsLocalization.AtPrime.isUnit_to_map_iff _
    (pointIdeal E I hI), Ideal.mem_primeCompl_iff]
  rfl

theorem local_mem_maximal_iff (f : A) :
    localMap E I hI f ∈ IsLocalRing.maximalIdeal (LocalRingAt E I hI) ↔ E f = 0 := by
  rw [localMap, RingHom.comp_apply,
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ (pointIdeal E I hI)]
  rfl

theorem local_map_ker :
    (RingHom.ker E).map (localMap E I hI) = IsLocalRing.maximalIdeal (LocalRingAt E I hI) := by
  have hk : RingHom.ker E = (pointIdeal E I hI).comap (Ideal.Quotient.mk I) := by
    exact Ideal.ext fun _ => Iff.rfl
  rw [localMap, ← Ideal.map_map, hk,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  exact Localization.AtPrime.map_eq_maximalIdeal

/-- Clearing denominators for an arbitrary ideal of the original ring. -/
theorem local_mem_iff (J : Ideal A) (x : A) :
    localMap E I hI x ∈ J.map (localMap E I hI) ↔
      ∃ s, E s ≠ 0 ∧ s * x ∈ I ⊔ J := by
  rw [localMap, RingHom.comp_apply, ← Ideal.map_map,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (pointIdeal E I hI).primeCompl]
  have mem (s : A) : Ideal.Quotient.mk I s * Ideal.Quotient.mk I x ∈
      J.map (Ideal.Quotient.mk I) ↔ s * x ∈ I ⊔ J := by
    rw [← map_mul, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_comm]
  constructor
  · rintro ⟨m, hm, hx⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective m
    exact ⟨s, hm, (mem s).mp hx⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨Ideal.Quotient.mk I s, hs, (mem s).mpr hx⟩

/-- Local divisibility is tested by clearing a denominator modulo the slice equations. -/
theorem local_dvd_iff (a b : A) :
    localMap E I hI a ∣ localMap E I hI b ↔ ∃ s t, E s ≠ 0 ∧ s * b - a * t ∈ I := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span, local_mem_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨x, hx, y, hy, eq⟩ := Submodule.mem_sup.mp h
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact ⟨s, t, hs, by rw [← eq, add_sub_cancel_right]; exact hx⟩
  · rintro ⟨s, t, hs, h⟩
    exact ⟨s, hs, Submodule.mem_sup.mpr
      ⟨_, h, a * t, Ideal.mem_span_singleton.mpr ⟨t, rfl⟩, sub_add_cancel _ _⟩⟩

/-- The first derivative test excludes membership in the square of the maximal ideal. -/
theorem local_first (f : A) (test : ∀ s, E s ≠ 0 → s * f ∉ I ⊔ (RingHom.ker E) ^ 2) :
    localMap E I hI f ∉ IsLocalRing.maximalIdeal (LocalRingAt E I hI) ^ 2 := by
  rw [← local_map_ker E I hI, ← Ideal.map_pow, local_mem_iff]
  rintro ⟨s, hs, h⟩
  exact test s hs h

/-- The image of a square times a local unit is divisible by the square,
and the second derivative test rules out divisibility by the cube. -/
theorem local_order (f u : A) (hu : E u ≠ 0)
    (test : ∀ s t : A, E s ≠ 0 → s * (f ^ 2 * u) - f ^ 3 * t ∉ I) :
    IsUnit (localMap E I hI u) ∧
      (localMap E I hI f) ^ 2 ∣ localMap E I hI (f ^ 2 * u) ∧
      ¬ (localMap E I hI f) ^ 3 ∣ localMap E I hI (f ^ 2 * u) := by
  refine ⟨(local_isUnit_iff E I hI u).mpr hu, ?_, ?_⟩
  · exact ⟨localMap E I hI u, by rw [map_mul, map_pow]⟩
  · rw [← map_pow, local_dvd_iff]
    rintro ⟨s, t, hs, h⟩
    exact test s t hs h

end Schubert.Jet
