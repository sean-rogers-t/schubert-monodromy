module

public import ThreeGlobal.ScaleInject
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Pole bounds on the scaled chart

Multiply a monic equation by a power of T so that all its coefficients lift
to the chart. A lift of the same degree has leading coefficient mapping to
that power of T. The integral normalization of the lifted equation gives a
pole bound without choosing a valuation on the ambient field.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place.Scale
open Polynomial

variable (K ι E R : Type) [Field K] [Field E] [Algebra K E]
    [Algebra (MvPolynomial ι K) E] [IsScalarTower K (MvPolynomial ι K) E]
    [CommRing R] [Algebra R (Omega E)]

private theorem lift_scaled (hb : ∀ c, b K ι E c ∈ Set.range (algebraMap R (Omega E)))
    (p : Polynomial (MvPolynomial ι K)) :
    ∃ m : ℕ, C (t E ^ m) * p.map ((algebraMap E (Omega E)).comp
      (algebraMap (MvPolynomial ι K) E)) ∈ lifts (algebraMap R (Omega E)) := by
  have pow_mem (k : ℕ) : C (t E ^ k) ∈ lifts (algebraMap R (Omega E)) := by
    rw [← b_none K ι E, ← map_pow]
    exact C'_mem_lifts (hb _)
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    obtain ⟨m, h, hh⟩ := b_clear K ι E c
    refine ⟨m, ?_⟩
    rw [map_monomial, C_mul_monomial, RingHom.comp_apply, hh]
    exact monomial_mem_lifts n (hb h)
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    refine ⟨m + n, ?_⟩
    rw [Polynomial.map_add, mul_add]
    apply add_mem
    · rw [Nat.add_comm, pow_add, map_mul, mul_assoc]
      exact mul_mem (pow_mem n) hm
    · rw [pow_add, map_mul, mul_assoc]
      exact mul_mem (pow_mem m) hn

/-- Every integral element on the original chart has a finite pole bound
on any ring containing the scaled chart. -/
theorem pole_bound (hb : ∀ c, b K ι E c ∈ Set.range (algebraMap R (Omega E)))
    (y : E) (hy : IsIntegral (MvPolynomial ι K) y) :
    ∃ m : ℕ, IsIntegral R (t E ^ m * algebraMap E (Omega E) y) := by
  obtain ⟨p, hp, hy⟩ := hy
  obtain ⟨m, hm⟩ := lift_scaled K ι E R hb p
  obtain ⟨q, hq, hd⟩ := exists_natDegree_eq_of_mem_lifts hm
  have lc : algebraMap R (Omega E) q.leadingCoeff = t E ^ m := by
    rw [leadingCoeff, ← coeff_map, hq, hd, coeff_natDegree, leadingCoeff_mul, leadingCoeff_C,
      (hp.map _).leadingCoeff, mul_one]
  have ev : q.eval₂ (algebraMap R (Omega E)) (algebraMap E (Omega E) y) = 0 := by
    rw [← eval_map, hq, eval_mul, eval_map, ← hom_eval₂, hy, map_zero, mul_zero]
  refine ⟨m, ?_⟩
  rw [← lc]
  exact RingHom.isIntegralElem_leadingCoeff_mul _ _ _ ev

variable (H : Type) [Field H] [Algebra R H] [IsFractionRing R H]
    [Algebra H (Omega E)] [IsScalarTower R H (Omega E)] [IsIntegrallyClosed R]

include H in
/-- When the original polynomial is T times an integral element, its quotient
lies in the fraction field of the scaled chart and hence in the normal base ring. -/
theorem normalized_quotient (hb : ∀ c, b K ι E c ∈ Set.range (algebraMap R (Omega E)))
    (c : MvPolynomial ι K) (a : Omega E) (ha : IsIntegral R a)
    (h : algebraMap E (Omega E) (algebraMap (MvPolynomial ι K) E c) = t E * a) :
    a ∈ Set.range (algebraMap R (Omega E)) := by
  obtain ⟨v, hv⟩ := hb (MvPolynomial.X none)
  rw [b_none] at hv
  obtain ⟨m, f, hf⟩ := b_clear K ι E c
  obtain ⟨w, hw⟩ := hb f
  let z := algebraMap R H w / (algebraMap R H v) ^ (m + 1)
  have hz : algebraMap H (Omega E) z = a := by
    unfold z
    rw [map_div₀, map_pow,
      ← IsScalarTower.algebraMap_apply R H (Omega E),
      ← IsScalarTower.algebraMap_apply R H (Omega E), hv, hw, ← hf, h, ← mul_assoc,
      ← pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (t_ne_zero E))]
  have iz : IsIntegral R z := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom R H (Omega E))
      (algebraMap H (Omega E)).injective).mp
    rwa [IsScalarTower.toAlgHom_apply, hz]
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp iz
  exact ⟨r, by rw [IsScalarTower.algebraMap_apply R H (Omega E), hr, hz]⟩

end ThreePlane.Place.Scale
