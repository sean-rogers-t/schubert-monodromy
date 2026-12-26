module

public import ThreeGlobal.ScaleBase
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Prime.Lemmas

/-!
# Separation on the scaled polynomial chart

Factor the substitution through the polynomial ring in T over the original
coordinate ring. Clearing powers of T suffices for separation. Primality of
the extra variable lets us cancel a denominator, and evaluating at T = 0
then detects a nonzero constant polynomial.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Place.Scale

open MvPolynomial

variable (K ι : Type) [Field K]

/-- Polynomial substitution before embedding the coefficients into the ambient field. -/
private def substPoly :
    MvPolynomial (Option ι) K →+* Polynomial (MvPolynomial ι K) :=
  eval₂Hom (Polynomial.C.comp C) fun j =>
    j.elim Polynomial.X fun i => Polynomial.X * Polynomial.C (X i)

private theorem substPoly_injective : Function.Injective (substPoly K ι) := by
  let B := MvPolynomial (Option ι) K
  let j := algebraMap B (FractionRing B)
  let u := j (X none)
  have hu : u ≠ 0 :=
    (map_ne_zero_iff j (IsFractionRing.injective B _)).mpr (X_ne_zero _)
  let lift := eval₂Hom (j.comp C) fun i : ι => j (X (some i)) / u
  let retraction := Polynomial.eval₂RingHom lift u
  have h : retraction.comp (substPoly K ι) = j := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [retraction, substPoly, RingHom.comp_apply, eval₂Hom_C, lift,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    · intro i
      cases i with
      | none => simp [retraction, substPoly, u]
      | some i =>
        simp only [retraction, substPoly, RingHom.comp_apply, eval₂Hom_X',
          Option.elim_some, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          Polynomial.eval₂_C, lift, mul_div_cancel₀ _ hu]
  intro f g hfg
  apply IsFractionRing.injective B (FractionRing B)
  change j f = j g
  rw [← h, RingHom.comp_apply, RingHom.comp_apply, hfg]

private theorem substPoly_clear (c : MvPolynomial ι K) :
    ∃ (m : ℕ) (h : MvPolynomial (Option ι) K),
      Polynomial.X ^ m * Polynomial.C c = substPoly K ι h := by
  induction c using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0, C r, ?_⟩
    simp [substPoly]
  | add p q hp hq =>
    obtain ⟨m, f, hf⟩ := hp
    obtain ⟨n, g, hg⟩ := hq
    refine ⟨m + n, X none ^ n * f + X none ^ m * g, ?_⟩
    have hX : substPoly K ι (X none) = Polynomial.X := by simp [substPoly]
    rw [map_add, mul_add, map_add, map_mul, map_mul, map_pow, map_pow, hX, ← hf, ← hg,
      ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, Nat.add_comm n m]
  | mul_X p i hp =>
    obtain ⟨m, f, hf⟩ := hp
    refine ⟨m + 1, f * X (some i), ?_⟩
    have hX : substPoly K ι (X (some i)) = Polynomial.X * Polynomial.C (X i) := by
      simp [substPoly]
    rw [map_mul, map_mul, hX, ← hf, pow_succ, mul_mul_mul_comm]

private theorem substPoly_separate (c : MvPolynomial ι K)
    (f g : MvPolynomial (Option ι) K) (hf : ¬X none ∣ f)
    (he : Polynomial.C c * substPoly K ι f = Polynomial.X * substPoly K ι g) : c = 0 := by
  obtain ⟨m, h, hh⟩ := substPoly_clear K ι c
  have hX : substPoly K ι (X none) = Polynomial.X := by simp [substPoly]
  have hdvd : X none ^ (m + 1) ∣ h * f := by
    refine ⟨g, substPoly_injective K ι ?_⟩
    rw [map_mul, map_mul, map_pow, hX, ← hh, mul_assoc, he, pow_succ, mul_assoc]
  obtain ⟨k, hk⟩ := prime_X.pow_dvd_of_dvd_mul_right _ hf hdvd
  rw [hk, map_mul, map_pow, hX, pow_succ, mul_assoc] at hh
  have eq := mul_left_cancel₀ (pow_ne_zero m Polynomial.X_ne_zero) hh
  simpa using congrArg (Polynomial.eval 0) eq

variable (E : Type) [Field E] [Algebra (MvPolynomial ι K) E]

private def inclPoly : Polynomial (MvPolynomial ι K) →+* Omega E :=
  (algebraMap (Polynomial E) (Omega E)).comp
    (Polynomial.mapRingHom (algebraMap (MvPolynomial ι K) E))

private theorem inclPoly_C (c : MvPolynomial ι K) :
    inclPoly K ι E (Polynomial.C c) =
      algebraMap E (Omega E) (algebraMap (MvPolynomial ι K) E c) := by
  rw [IsScalarTower.algebraMap_apply E (Polynomial E) (Omega E)]
  simp only [inclPoly, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
    Polynomial.algebraMap_eq]

private theorem inclPoly_X : inclPoly K ι E Polynomial.X = t E := by
  simp [inclPoly, t]

private theorem inclPoly_injective (hinj : Function.Injective (algebraMap (MvPolynomial ι K) E)) :
    Function.Injective (inclPoly K ι E) :=
  (IsFractionRing.injective (Polynomial E) (Omega E)).comp (Polynomial.map_injective _ hinj)

variable [Algebra K E] [IsScalarTower K (MvPolynomial ι K) E]

private theorem inclPoly_subst (f : MvPolynomial (Option ι) K) :
    inclPoly K ι E (substPoly K ι f) = b K ι E f := by
  have eq : (inclPoly K ι E).comp (substPoly K ι) = (b K ι E).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, substPoly, eval₂Hom_C, RingHom.comp_apply, inclPoly_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, b, aeval_C,
        IsScalarTower.algebraMap_apply K E (Omega E),
        IsScalarTower.algebraMap_apply K (MvPolynomial ι K) E]
      rfl
    · intro i
      change inclPoly K ι E (substPoly K ι (X i)) = b K ι E (X i)
      rw [substPoly, eval₂Hom_X']
      cases i with
      | none => rw [Option.elim_none, inclPoly_X, b_none]
      | some i => rw [Option.elim_some, map_mul, inclPoly_X, inclPoly_C, b_some]
  exact DFunLike.congr_fun eq f

/-- The inclusion of A[T] into E(T) realizes the scaled chart as a
subring of its image. This identifies the coefficient map as well as T. -/
theorem polynomial_model (hinj : Function.Injective (algebraMap (MvPolynomial ι K) E)) :
    ∃ φ : Polynomial (MvPolynomial ι K) →+* Omega E, Function.Injective φ ∧
      (∀ p, φ (Polynomial.C p) = algebraMap E (Omega E) (algebraMap (MvPolynomial ι K) E p)) ∧
      φ Polynomial.X = t E ∧ ∀ p, (b K ι E).toRingHom p ∈ Set.range φ :=
  ⟨inclPoly K ι E, inclPoly_injective K ι E hinj, inclPoly_C K ι E, inclPoly_X K ι E,
    fun p => ⟨_, inclPoly_subst K ι E p⟩⟩

/-- Scaling all coordinates by an independent T preserves algebraic independence. -/
theorem b_injective (hinj : Function.Injective (algebraMap (MvPolynomial ι K) E)) :
    Function.Injective (b K ι E) := by
  intro f g he
  apply substPoly_injective K ι
  apply inclPoly_injective K ι E hinj
  rwa [inclPoly_subst, inclPoly_subst]

/-- Clearing powers of T places every original polynomial in the scaled chart. -/
theorem b_clear (c : MvPolynomial ι K) :
    ∃ (m : ℕ) (h : MvPolynomial (Option ι) K),
      t E ^ m * algebraMap E (Omega E) (algebraMap (MvPolynomial ι K) E c) = b K ι E h := by
  obtain ⟨m, h, hh⟩ := substPoly_clear K ι c
  refine ⟨m, h, ?_⟩
  rw [← inclPoly_subst, ← hh, map_mul, map_pow, inclPoly_X, inclPoly_C]

/-- An original polynomial divisible by T in the chart localized at (T) vanishes. -/
theorem b_separation (hinj : Function.Injective (algebraMap (MvPolynomial ι K) E))
    (c : MvPolynomial ι K) (f g : MvPolynomial (Option ι) K) (hf : ¬X none ∣ f)
    (he : algebraMap E (Omega E) (algebraMap (MvPolynomial ι K) E c) * b K ι E f =
      t E * b K ι E g) : c = 0 := by
  apply substPoly_separate K ι c f g hf
  apply inclPoly_injective K ι E hinj
  rwa [map_mul, map_mul, inclPoly_C, inclPoly_X, inclPoly_subst, inclPoly_subst]

end ThreePlane.Place.Scale
