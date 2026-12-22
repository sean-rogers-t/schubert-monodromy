module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section
namespace Schubert.Analytic.PenRoots
open Polynomial UniqueFactorizationMonoid
open scoped nonZeroDivisors

/-!
# Removing repeated factors in a family of univariate polynomials

Over the fraction field the radical is separable in characteristic zero.
After clearing denominators we retain both divisibility relations and a
Bézout identity for the radical and its derivative. All three identities
survive specialization away from a single nonzero coefficient.
-/

variable {R : Type*} [CommRing R] [IsDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private theorem clear (p : K[X]) :
    ∃ (a : R) (q : R[X]), a ≠ 0 ∧ q.map (algebraMap R K) = C (algebraMap R K a) * p := by
  obtain ⟨a, ha, e⟩ := IsLocalization.integerNormalization_spec R⁰ p
  rw [Algebra.smul_def, algebraMap_apply] at e
  exact ⟨a, _, nonZeroDivisors.ne_zero ha, e⟩

private theorem clear_dvd {p q : R[X]}
    (h : p.map (algebraMap R K) ∣ q.map (algebraMap R K)) :
    ∃ a : R, a ≠ 0 ∧ p ∣ C a * q := by
  obtain ⟨r, e⟩ := h
  obtain ⟨a, s, ha, hs⟩ := clear (R := R) r
  refine ⟨a, ha, s, ?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  rw [Polynomial.map_mul, map_C, Polynomial.map_mul, e, hs, mul_left_comm]

private theorem clear_separable {p : R[X]} (h : (p.map (algebraMap R K)).Separable) :
    ∃ (a : R) (u v : R[X]), a ≠ 0 ∧ u * p + v * p.derivative = C a := by
  obtain ⟨r, s, e⟩ := h
  obtain ⟨a, u, ha, hu⟩ := clear (R := R) r
  obtain ⟨b, v, hb, hv⟩ := clear (R := R) s
  refine ⟨a*b, C b * u, C a * v, mul_ne_zero ha hb, ?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, map_C, map_C, map_C, hu, hv, ← derivative_map, _root_.map_mul,
    _root_.map_mul, ← mul_assoc, mul_comm (C (algebraMap R K b)), ← mul_assoc,
    mul_assoc, mul_assoc (C (algebraMap R K a) * _), ← mul_add, e, mul_one]

private theorem reduced (K : Type*) [Field K] [CharZero K] [Algebra R K]
    [IsFractionRing R K] {p : R[X]} (hp : p ≠ 0) :
    ∃ (q : R[X]) (n : ℕ), (q.map (algebraMap R K)).Separable ∧
      q.map (algebraMap R K) ∣ p.map (algebraMap R K) ∧
      p.map (algebraMap R K) ∣ (q ^ n).map (algebraMap R K) := by
  classical
  let f := algebraMap R K
  have hf : p.map f ≠ 0 := (Polynomial.map_eq_zero_iff (IsFractionRing.injective R K)).not.mpr hp
  obtain ⟨a, q, ha, hq⟩ := clear (R := R) (radical (p.map f))
  have hunit : IsUnit (C (f a)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff f (IsFractionRing.injective R K)).mpr ha))
  have he : Associated (q.map f) (radical (p.map f)) := by
    rw [show q.map f = _ from hq]
    exact associated_unit_mul_left _ _ hunit
  obtain ⟨n, hn⟩ := (exists_dvd_pow_iff_radical_dvd hf).mpr he.dvd'
  exact ⟨q, n, he.symm.separable (PerfectField.separable_iff_squarefree.mpr squarefree_radical),
    he.dvd.trans radical_dvd_self, by rw [Polynomial.map_pow]; exact hn⟩

omit [IsDomain R] in
private theorem spec_separable {a : R} {p u v : R[X]}
    (h : u * p + v * p.derivative = C a) {L : Type*} [Field L] (f : R →+* L)
    (ha : f a ≠ 0) : (p.map f).Separable := by
  have e := congrArg (Polynomial.map f) h
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C,
    ← derivative_map] at e
  refine ⟨C (f a)⁻¹ * u.map f, C (f a)⁻¹ * v.map f, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, e, ← _root_.map_mul, inv_mul_cancel₀ ha,
    _root_.map_one]

omit [IsDomain R] in
private theorem spec_dvd {a : R} {p q : R[X]} (h : p ∣ C a * q)
    {L : Type*} [Field L] (f : R →+* L) (ha : f a ≠ 0) (t : L)
    (ht : (p.map f).eval t = 0) : (q.map f).eval t = 0 := by
  obtain ⟨r, e⟩ := h
  have e' := congrArg (fun z : R[X] => (z.map f).eval t) e
  simp only [Polynomial.map_mul, map_C, eval_mul, eval_C, ht, zero_mul] at e'
  exact (mul_eq_zero.mp e').resolve_left ha

/-- A separable replacement whose roots agree with the original polynomial on a
principal open. Its degree is constant there, including degree zero. -/
theorem specialize [CharZero R] {p : R[X]} (hp : p ≠ 0) (L : Type*) [Field L] :
    ∃ (q : R[X]) (d : R), d ≠ 0 ∧ ∀ f : R →+* L, f d ≠ 0 →
      (q.map f).Separable ∧ (q.map f).natDegree = q.natDegree ∧
      ∀ t : L, p.eval₂ f t = 0 ↔ (q.map f).eval t = 0 := by
  classical
  let : CharZero (FractionRing R) := charZero_of_injective_algebraMap
    (IsFractionRing.injective R (FractionRing R))
  obtain ⟨q, n, hs, hqp, hpq⟩ := reduced (FractionRing R) hp
  obtain ⟨a, ha, ea⟩ := clear_dvd hqp
  obtain ⟨b, hb, eb⟩ := clear_dvd hpq
  obtain ⟨c, u, v, hc, ec⟩ := clear_separable hs
  have hq : q ≠ 0 := by
    intro eq
    exact hs.ne_zero (by rw [eq, Polynomial.map_zero])
  have hl := leadingCoeff_ne_zero.mpr hq
  refine ⟨q, a*b*c*q.leadingCoeff, mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hl, ?_⟩
  intro f h
  simp only [_root_.map_mul, ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨⟨⟨ha', hb'⟩, hc'⟩, hl'⟩ := h
  refine ⟨spec_separable ec f hc', natDegree_map_of_leadingCoeff_ne_zero f hl', ?_⟩
  intro t
  rw [eval₂_eq_eval_map]
  refine ⟨fun ht => ?_, spec_dvd ea f ha' t⟩
  have hz := spec_dvd eb f hb' t ht
  rw [Polynomial.map_pow, eval_pow] at hz
  exact eq_zero_of_pow_eq_zero hz

end Schubert.Analytic.PenRoots

