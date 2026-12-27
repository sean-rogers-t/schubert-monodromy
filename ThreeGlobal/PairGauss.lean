module

public import ThreeGlobal.PairLiftsTensor
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Adding independent variables to a pointed local ring

At the generic point of the polynomial fiber, the extended prime has
the same height as the original one. A denominator there has a unit
coefficient whenever the original point reflects units, so divisibility
of constants descends to the original ring.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open MvPolynomial

variable {T L : Type} [CommRing T] [Field L] (W : Type) (q : T →+* L)

/-- Add variables whose values at the special point are independent. -/
def gauss : MvPolynomial W T →+* FractionRing (MvPolynomial W L) :=
  (algebraMap (MvPolynomial W L) _).comp (MvPolynomial.map q)

theorem gauss_eq_zero (p : MvPolynomial W T) :
    gauss W q p = 0 ↔ ∀ d, q (p.coeff d) = 0 := by
  rw [gauss, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff]
  constructor
  · intro h d
    rw [← coeff_map q, h]
    rfl
  intro h
  apply MvPolynomial.ext
  intro d
  rw [coeff_map, h]
  rfl

/-- The generic point on the special fiber is defined by the extended prime. -/
theorem gauss_ker :
    RingHom.ker (gauss W q) =
      (RingHom.ker q).map (algebraMap T (MvPolynomial W T)) := by
  rw [MvPolynomial.algebraMap_eq]
  apply le_antisymm
  · intro p hp
    have hc := (gauss_eq_zero W q p).mp hp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro d _
    rw [monomial_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc d))
  rw [Ideal.map_le_iff_le_comap]
  intro t ht
  change gauss W q (C t) = 0
  rw [gauss, RingHom.comp_apply, map_C, show q t = 0 from ht, map_zero, map_zero]

theorem gauss_liesOver :
    (RingHom.ker (gauss W q)).LiesOver (RingHom.ker q) := by
  constructor
  apply Ideal.ext
  intro t
  change q t = 0 ↔ gauss W q (C t) = 0
  rw [gauss, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, map_C]
  exact ((MvPolynomial.C_injective W L).eq_iff' (map_zero C)).symm

theorem gauss_domain [IsDomain T] : IsDomain (AtValue (gauss W q)) := inferInstance

theorem gauss_noetherian [Finite W] [IsNoetherianRing T] :
    IsNoetherianRing (AtValue (gauss W q)) := inferInstance

/-- A flat extension to a polynomial ring preserves the height of the
prime obtained by simply extending the defining ideal. -/
theorem gauss_height [Finite W] [IsNoetherianRing T] :
    (RingHom.ker (gauss W q)).height = (RingHom.ker q).height := by
  have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  have : (RingHom.ker (gauss W q)).IsPrime := RingHom.ker_isPrime (gauss W q)
  have := gauss_liesOver W q
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (RingHom.ker q),
    ← gauss_ker W q, Ideal.map_quotient_self, Ideal.height_bot, add_zero]

theorem gauss_krullDimLE [Finite W] [IsNoetherianRing T] [Ring.KrullDimLE 1 T] :
    Ring.KrullDimLE 1 (AtValue (gauss W q)) := by
  have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  have : (RingHom.ker (gauss W q)).IsPrime := RingHom.ker_isPrime (gauss W q)
  rw [Ring.krullDimLE_iff,
    IsLocalization.AtPrime.ringKrullDim_eq_height (RingHom.ker (gauss W q)), gauss_height]
  exact Ideal.height_le_ringKrullDim_of_isPrime.trans (Ring.krullDimLE_iff.mp inferInstance)

variable [IsLocalHom q]

/-- A generic denominator contains a coefficient already invertible
in the starting ring. -/
theorem gauss_unit_coeff {p : MvPolynomial W T} (hp : gauss W q p ≠ 0) :
    ∃ d, IsUnit (p.coeff d) := by
  obtain ⟨d, hd⟩ := not_forall.mp (mt (gauss_eq_zero W q p).mpr hp)
  exact ⟨d, (isUnit_map_iff q _).mp (isUnit_iff_ne_zero.mpr hd)⟩

variable [IsDomain T]

/-- Divisibility of constants descends by comparing one coefficient
after clearing a generic denominator. -/
theorem gauss_dvd_iff (u v : T) :
    algebraMap T (AtValue (gauss W q)) u ∣ algebraMap T (AtValue (gauss W q)) v ↔
      u ∣ v := by
  refine ⟨?_, map_dvd _⟩
  rintro ⟨z, hz⟩
  have : (RingHom.ker (gauss W q)).IsPrime := RingHom.ker_isPrime (gauss W q)
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (RingHom.ker (gauss W q)).primeCompl z
  obtain ⟨d, hd⟩ := gauss_unit_coeff W q (p := s.val) s.property
  have he : C v * s.val = C u * p := by
    apply IsLocalization.injective (AtValue (gauss W q))
      (RingHom.ker (gauss W q)).primeCompl_le_nonZeroDivisors
    rw [map_mul, map_mul]
    change algebraMap T (AtValue (gauss W q)) v * _ =
      algebraMap T (AtValue (gauss W q)) u * _
    rw [hz, mul_assoc, hs]
  apply hd.dvd_mul_right.mp
  refine ⟨p.coeff d, ?_⟩
  rw [← coeff_C_mul, he, coeff_C_mul]

/-- Principality of the generic extension forces every pair of
elements in the original ring to be comparable for divisibility. -/
theorem gauss_comparable [IsPrincipalIdealRing (AtValue (gauss W q))] (u v : T) :
    u ∣ v ∨ v ∣ u := by
  rw [← gauss_dvd_iff W q u v, ← gauss_dvd_iff W q v u]
  obtain ⟨z, hz | hz⟩ := ValuationRing.cond
    (algebraMap T (AtValue (gauss W q)) u) (algebraMap T (AtValue (gauss W q)) v)
  · exact Or.inl ⟨z, hz.symm⟩
  exact Or.inr ⟨z, hz.symm⟩

theorem gauss_not_principal {u v : T} (huv : ¬ u ∣ v) (hvu : ¬ v ∣ u) :
    ¬ IsPrincipalIdealRing (AtValue (gauss W q)) := by
  intro h
  exact (gauss_comparable W q u v).elim huv hvu

end ThreePlane.Pair
