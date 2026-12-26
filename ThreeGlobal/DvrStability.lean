module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Tactic.Ring

/-!
# Derivatives at a divisor with residue characteristic zero

A derivation preserving a discrete valuation ring and killing a uniformizer preserves
the full integral closure in an extension of its fraction field. At a finite stage
we clear denominators on all the integral elements simultaneously. A maximal ideal
dividing the common denominator ideal could be cancelled, even at a ramified prime.
-/

@[expose] public section

noncomputable section

namespace ThreePlane.Place

open Polynomial
open scoped nonZeroDivisors

variable {R K B L E F : Type*}

/-- Restrict a derivation to any stable subring presented by an injection. -/
private theorem descend_derivation [CommRing K] [CommRing E] [CommRing B] [Algebra K E]
    (D : Derivation K E E) (f : B →+* E) (hf : Function.Injective f)
    (closed : ∀ x, D (f x) ∈ Set.range f) :
    ∃ d : Derivation ℤ B B, ∀ x, f (d x) = D (f x) := by
  choose g hg using closed
  let δ : B →+ B :=
    { toFun := g
      map_zero' := hf (by rw [hg, map_zero, map_zero])
      map_add' := fun x y => hf (by rw [hg, map_add, map_add, map_add, hg, hg]) }
  refine ⟨Derivation.mk' δ.toIntLinearMap ?_, hg⟩
  intro x y
  change g (x * y) = x * g y + y * g x
  apply hf
  rw [hg, map_mul, D.leibniz, map_add, map_mul, map_mul, hg, hg, smul_eq_mul, smul_eq_mul]

/-- If the coefficient derivatives lie in an additive subgroup stable under
multiplication by powers of x, differentiation acts by the usual chain rule
modulo this subgroup. We apply this to a subfield and to an ideal. -/
private theorem derivative_aeval_mod [CommRing K] [CommRing B] [CommRing R]
    [Algebra K B] [Algebra R B] (D : Derivation K B B) (x : B) (H : AddSubgroup B)
    (mul : ∀ n : ℕ, ∀ y ∈ H, x ^ n * y ∈ H)
    (coefs : ∀ r : R, D (algebraMap R B r) ∈ H) (p : R[X]) :
    D (aeval x p) - aeval x (derivative p) * D x ∈ H := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, add_mul, add_sub_add_comm]
    exact H.add_mem hp hq
  | monomial n r =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial, map_mul (algebraMap R B),
      map_natCast (algebraMap R B),
      D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      ← mul_assoc, ← mul_assoc, add_sub_cancel_left]
    exact mul n _ (coefs r)

/-- Each element of the prime above t has some power in (t) after
multiplying by an element outside the prime. -/
private theorem power_in_parameter [CommRing B] [Ring.DimensionLEOne B]
    (m : Ideal B) [hm : m.IsPrime] (t : B) (ht : t ≠ 0) {x : B} (hx : x ∈ m) :
    ∃ (n : ℕ) (s : B), s ∉ m ∧ t ∣ x ^ n * s := by
  by_contra h
  let S := Submonoid.powers x ⊔ m.primeCompl
  obtain ⟨p, hp, le, disj⟩ := Ideal.exists_le_prime_disjoint (Ideal.span {t}) S (by
    apply Set.disjoint_left.mpr
    intro z hz hS
    obtain ⟨w, hw, s, hs, rfl⟩ := Submonoid.mem_sup.mp hS
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff w x).mp hw
    exact h ⟨n, s, hs, Ideal.mem_span_singleton.mp hz⟩)
  have tp : t ∈ p := le (Ideal.mem_span_singleton_self t)
  have pn : p ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at tp
    exact ht tp
  have pm : p ≤ m := by
    intro a ha
    by_contra an
    exact Set.disjoint_left.mp disj ha (Submonoid.mem_sup_right an)
  rw [← (hp.isMaximal pn).eq_of_le hm.ne_top pm] at hx
  exact Set.disjoint_left.mp disj hx (Submonoid.mem_sup_left (Submonoid.mem_powers x))

/-- Differentiating x^(n+1) s ∈ (t) exhibits x^n times a new coefficient
in (t). If D x had nonzero residue, that coefficient would still be
outside m. Here we need every positive integer to be a unit. -/
private theorem preserve_prime [CommRing B] [Ring.DimensionLEOne B]
    (D : Derivation ℤ B B) (m : Ideal B) [hm : m.IsPrime]
    (units : ∀ n : ℕ, n ≠ 0 → IsUnit (n : B))
    (t : B) (ht : t ≠ 0) (tm : t ∈ m) (dt : D t = 0)
    (x : B) (hx : x ∈ m) : D x ∈ m := by
  obtain ⟨n, s, hs, dv⟩ := power_in_parameter m t ht hx
  by_contra h
  induction n generalizing s with
  | zero =>
    rw [pow_zero, one_mul] at dv
    exact hs (m.mem_of_dvd dv tm)
  | succ n ih =>
    obtain ⟨u, hu⟩ := dv
    have eq := congrArg D hu
    rw [D.leibniz, D.leibniz, D.leibniz_pow, dt, smul_zero, add_zero,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      Nat.succ_sub_one] at eq
    apply ih (x * D s + s * (↑(n + 1) * D x))
    · rw [m.add_mem_iff_right (m.mul_mem_right _ hx)]
      exact hm.mul_notMem hs (hm.mul_notMem (m.notMem_of_isUnit (units _ n.succ_ne_zero)) h)
    · refine ⟨D u, ?_⟩
      rw [← eq, pow_succ]
      ring

/-- The residue derivation is zero. If D x were nonzero in the residue
field, every successive polynomial derivative of a monic integral equation
would vanish at the residue of x, including the top constant factorial. -/
private theorem residue_vanish [CommRing B] [Ring.DimensionLEOne B]
    [CommRing R] [Algebra R B] [Algebra.IsIntegral R B]
    (D : Derivation ℤ B B) (m : Ideal B) [hm : m.IsPrime]
    (units : ∀ n : ℕ, n ≠ 0 → IsUnit (n : B))
    (t : B) (ht : t ≠ 0) (tm : t ∈ m) (dt : D t = 0)
    (base : ∀ r : R, D (algebraMap R B r) ∈ m)
    (x : B) : D x ∈ m := by
  by_contra h
  obtain ⟨p, hp, root⟩ := Algebra.IsIntegral.isIntegral (R := R) x
  have allDer (n : ℕ) : aeval x (derivative^[n] p) ∈ m := by
    induction n with
    | zero =>
      change aeval x p = 0 at root
      rw [Function.iterate_zero_apply, root]
      exact m.zero_mem
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h₁ := preserve_prime D m units t ht tm dt _ ih
      have h₂ := derivative_aeval_mod D x m.toAddSubgroup
        (fun _ _ => m.mul_mem_left _) base (derivative^[n] p)
      exact (hm.mem_or_mem ((m.sub_mem_iff_right h₁).mp h₂)).resolve_right h
  have hd : (derivative^[p.natDegree] p).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using natDegree_iterate_derivative p p.natDegree)
  have top := allDer p.natDegree
  rw [eq_C_of_natDegree_eq_zero hd, aeval_C, coeff_iterate_derivative,
    zero_add, hp.coeff_natDegree, nsmul_one, map_natCast, Nat.descFactorial_self] at top
  exact m.notMem_of_isUnit (units _ (Nat.factorial_ne_zero _)) top

section Denominators

variable [CommRing B] [Field L] [Algebra B L]

/-- All simultaneous denominators for derivatives of elements of B. -/
private def denominators (B : Type*) [CommRing B] [Algebra B L]
    (D : Derivation ℤ L L) : Ideal B where
  carrier := {a | ∀ x : B, algebraMap B L a * D (algebraMap B L x) ∈ Set.range (algebraMap B L)}
  zero_mem' := by
    intro x
    exact ⟨0, by rw [map_zero, zero_mul]⟩
  add_mem' := by
    intro a b ha hb x
    obtain ⟨u, hu⟩ := ha x
    obtain ⟨v, hv⟩ := hb x
    exact ⟨u + v, by rw [map_add, map_add, add_mul, hu, hv]⟩
  smul_mem' := by
    intro a b hb x
    obtain ⟨u, hu⟩ := hb x
    exact ⟨a * u, by rw [smul_eq_mul, map_mul, map_mul, hu, mul_assoc]⟩

variable [IsFractionRing B L]

/-- An element of the fraction field carrying a nonzero ideal into
itself is integral. We use cancellation of ideals in a Dedekind domain. -/
private theorem cancel_ideal [IsDedekindDomain B]
    (m : Ideal B) (hm : m ≠ 0) (w : L)
    (stable : ∀ a ∈ m, ∃ b ∈ m, algebraMap B L b = algebraMap B L a * w) :
    w ∈ Set.range (algebraMap B L) := by
  obtain ⟨a, ha, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  obtain ⟨b, _, hb⟩ := stable a ha
  have le : Ideal.span {b} * m ≤ Ideal.span {a} * m := by
    apply Ideal.span_singleton_mul_le_span_singleton_mul.mpr
    intro z hz
    obtain ⟨u, hu, eq⟩ := stable z hz
    refine ⟨u, hu, IsFractionRing.injective B L ?_⟩
    rw [map_mul, map_mul, hb, eq, mul_assoc, mul_comm w]
  rw [mul_comm _ m, mul_comm _ m] at le
  obtain ⟨c, hc⟩ := Ideal.span_singleton_le_span_singleton.mp
    ((mul_le_mul_iff_right₀ (pos_iff_ne_zero.mpr hm)).mp le)
  refine ⟨c, mul_left_cancel₀ (show algebraMap B L a ≠ 0 from
    (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hn) ?_⟩
  rw [← map_mul, ← hc, hb]

variable [CommRing R] [Algebra R B] [Algebra R L] [IsScalarTower R B L]

/-- Clearing denominators on module generators suffices by the Leibniz rule. -/
private theorem denominators_nonzero [IsDomain B] [Module.Finite R B]
    (D : Derivation ℤ L L)
    (base : ∀ r : R, D (algebraMap R L r) ∈ Set.range (algebraMap R L)) :
    denominators B D ≠ 0 := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := B)
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples B⁰ s
    (fun x => D (algebraMap B L x))
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨a, ?_, mem_nonZeroDivisors_iff_ne_zero.mp a.property⟩
  intro x
  have hx : x ∈ Submodule.span R (s : Set B) := hs.symm ▸ Submodule.mem_top
  change algebraMap B L a * D (algebraMap B L x) ∈ Set.range (algebraMap B L)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have h := ha x hx
    rw [Algebra.smul_def] at h
    exact h
  | zero => exact ⟨0, by rw [map_zero, map_zero, mul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, map_add, map_add, mul_add, hu, hv]⟩
  | smul r x _ hx =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨b, hb⟩ := base r
    refine ⟨algebraMap R B r * u + a.val * x * algebraMap R B b, ?_⟩
    rw [Algebra.smul_def, map_add, map_mul, map_mul, map_mul, map_mul,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, D.leibniz,
      smul_eq_mul, smul_eq_mul, hu, hb]
    ring

/-- Every common denominator in a maximal ideal sends the derivatives
into that same ideal. The scaled derivation kills the parameter and acts
as zero on the image of R modulo m. -/
private theorem denominators_residue [Ring.DimensionLEOne B] [Algebra.IsIntegral R B]
    (D : Derivation ℤ L L) (m : Ideal B) [m.IsMaximal]
    (units : ∀ n : ℕ, n ≠ 0 → IsUnit (n : B))
    (t : R) (ht : algebraMap R B t ≠ 0) (tm : algebraMap R B t ∈ m)
    (dt : D (algebraMap R L t) = 0)
    (base : ∀ r : R, D (algebraMap R L r) ∈ Set.range (algebraMap R L))
    (a : B) (ha : a ∈ denominators B D) (am : a ∈ m) (x : B) :
    ∃ y ∈ m, algebraMap B L y = algebraMap B L a * D (algebraMap B L x) := by
  obtain ⟨δ, hδ⟩ := descend_derivation (algebraMap B L a • D) (algebraMap B L)
    (IsFractionRing.injective B L) ha
  have eq (u : B) : algebraMap B L (δ u) = algebraMap B L a * D (algebraMap B L u) := hδ u
  refine ⟨δ x, residue_vanish δ m units _ ht tm ?_ (R := R) ?_ x, eq x⟩
  · apply IsFractionRing.injective B L
    rw [eq, ← IsScalarTower.algebraMap_apply, dt, mul_zero, map_zero]
  · intro r
    obtain ⟨b, hb⟩ := base r
    have he : δ (algebraMap R B r) = a * algebraMap R B b := by
      apply IsFractionRing.injective B L
      rw [eq, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hb]
    rw [he]
    exact m.mul_mem_right _ am

/-- Cancellation forces the common denominator ideal to be the unit ideal. -/
private theorem denominators_top [IsDedekindDomain B] [Module.Finite R B]
    [IsLocalRing R] (D : Derivation ℤ L L)
    (units : ∀ n : ℕ, n ≠ 0 → IsUnit (n : B))
    (t : R) (ht : algebraMap R B t ≠ 0) (nonunit : ¬ IsUnit t)
    (dt : D (algebraMap R L t) = 0)
    (base : ∀ r : R, D (algebraMap R L r) ∈ Set.range (algebraMap R L)) :
    denominators B D = ⊤ := by
  have hj : denominators B D ≠ 0 := denominators_nonzero D base
  by_contra h
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ h
  have tm : algebraMap R B t ∈ m := by
    rw [← Ideal.mem_under R m,
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal m),
      IsLocalRing.mem_maximalIdeal]
    exact nonunit
  obtain ⟨I, he⟩ := Ideal.dvd_iff_le.mpr le
  rw [he] at hj
  have hI : I ≤ denominators B D := by
    intro b hb x
    apply cancel_ideal m (left_ne_zero_of_mul hj)
    intro c hc
    have hj' : c * b ∈ denominators B D := he.symm ▸ Ideal.mul_mem_mul hc hb
    obtain ⟨y, hy, eq⟩ := denominators_residue D m units t ht tm dt base (c * b) hj' (le hj') x
    refine ⟨y, hy, ?_⟩
    rw [eq, map_mul, mul_assoc]
  rw [he] at hI
  have ht' : (1 : Ideal B) ≤ m := by
    apply (mul_le_mul_iff_right₀ (pos_iff_ne_zero.mpr (right_ne_zero_of_mul hj))).mp
    rw [mul_one, mul_comm I]
    exact hI
  rw [Ideal.one_eq_top] at ht'
  exact hm.ne_top (top_unique ht')

end Denominators

section Finite

variable [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Field L] [Algebra R L]
    [Algebra F L] [IsScalarTower R F L] [FiniteDimensional F L]

include F in
/-- The integral closure is finite and Dedekind at every finite stage. -/
private theorem finite_integral_derivative (v : K →+* R) (D : Derivation ℤ L L)
    (t : R) (ht : Irreducible t) (dt : D (algebraMap R L t) = 0)
    (base : ∀ r : R, D (algebraMap R L r) ∈ Set.range (algebraMap R L))
    (z : L) (hz : IsIntegral R z) : IsIntegral R (D z) := by
  let : Algebra K F := ((algebraMap R F).comp v).toAlgebra
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let B := integralClosure R L
  have : Module.Finite R B := IsIntegralClosure.finite R F L B
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain R F L B
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension R F L B
  have units (n : ℕ) (hn : n ≠ 0) : IsUnit (n : B) := by
    have h := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero (R := K).mpr hn)).map
      ((algebraMap R B).comp v)
    rwa [map_natCast] at h
  have ht' : algebraMap R B t ≠ 0 := by
    intro h
    have he : algebraMap R L t = 0 := by rw [IsScalarTower.algebraMap_apply R B L, h, map_zero]
    rw [IsScalarTower.algebraMap_apply R F L, map_eq_zero_iff _ (algebraMap F L).injective,
      map_eq_zero_iff _ (IsFractionRing.injective R F)] at he
    exact ht.ne_zero he
  have one := (Ideal.eq_top_iff_one _).mp
    (denominators_top D units t ht' ht.not_isUnit dt base)
  obtain ⟨u, hu⟩ := one (⟨z, hz⟩ : B)
  rw [map_one, one_mul] at hu
  change (u : L) = D z at hu
  rw [← hu]
  exact u.property

end Finite

section Extension

variable [Field K] [Field F] [Field E] [Algebra F E] [Algebra K E]
    [CommRing R] [Algebra R F] [Algebra R E] [IsFractionRing R F] [IsScalarTower R F E]

/-- Stability of the base ring gives stability of its fraction field. -/
private theorem preserve_fractions (D : Derivation K E E)
    (base : ∀ r : R, D (algebraMap R E r) ∈ Set.range (algebraMap R E))
    (M : IntermediateField F E) (u : F) : D (algebraMap F E u) ∈ M := by
  have mem (r : R) : algebraMap R E r ∈ M := by
    rw [IsScalarTower.algebraMap_apply R F E]
    exact M.algebraMap_mem _
  have diff (r : R) : D (algebraMap R E r) ∈ M := by
    obtain ⟨s, hs⟩ := base r
    rw [← hs]
    exact mem s
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R u
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    div_eq_mul_inv, D.leibniz, D.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul, sq]
  have inv := M.inv_mem (mem b)
  exact M.add_mem (M.mul_mem (mem a) (M.mul_mem (M.neg_mem (M.mul_mem inv inv)) (diff b)))
    (M.mul_mem inv (diff a))

/-- A finite intermediate field is stable by separability, regardless
of the degree and the transcendence degree of the ambient extension. -/
private theorem preserve_intermediate [CharZero F] (D : Derivation K E E)
    (base : ∀ r : R, D (algebraMap R E r) ∈ Set.range (algebraMap R E))
    (M : IntermediateField F E) [FiniteDimensional F M] (x : M) :
    D (algebraMap M E x) ∈ Set.range (algebraMap M E) := by
  let w := algebraMap M E x
  have hw : IsIntegral F w := (IsIntegral.of_finite F x).algebraMap
  have ne := (minpoly.irreducible hw).separable.aeval_derivative_ne_zero (minpoly.aeval F w)
  have he : aeval w (derivative (minpoly F w)) ∈ M := by
    rw [show w = algebraMap M E x from rfl, aeval_algebraMap_apply]
    exact Subtype.property _
  have mul (n : ℕ) (y : E) (hy : y ∈ M) : w ^ n * y ∈ M :=
    M.mul_mem (M.toSubalgebra.pow_mem x.property n) hy
  have hd := derivative_aeval_mod D w M.toSubfield.toAddSubgroup mul
    (preserve_fractions D base M) (minpoly F w)
  rw [minpoly.aeval, map_zero, zero_sub] at hd
  have hm := M.div_mem (M.neg_mem hd) he
  rw [neg_neg, mul_div_cancel_left₀ _ ne] at hm
  exact ⟨⟨D w, hm⟩, rfl⟩

end Extension

/-- A derivation preserving a discrete valuation ring of residue characteristic
zero and killing a uniformizer preserves its integral closure in every extension
of the fraction field. The homomorphism v guarantees residue characteristic zero. -/
theorem dvr_integral_derivative [Field K] [CharZero K] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field F] [Field E] [Algebra R F] [IsFractionRing R F]
    [Algebra R E] [Algebra F E] [IsScalarTower R F E] [Algebra K E]
    (v : K →+* R) (D : Derivation K E E) (t : R) (ht : Irreducible t)
    (dt : D (algebraMap R E t) = 0)
    (base : ∀ r : R, D (algebraMap R E r) ∈ Set.range (algebraMap R E))
    (z : E) (hz : IsIntegral R z) : IsIntegral R (D z) := by
  let M := IntermediateField.adjoin F ({z} : Set E)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : CharZero F := (algebraMap F E).charZero
  have : FiniteDimensional F M := IntermediateField.adjoin.finiteDimensional hz.tower_top
  have : IsScalarTower R M E := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    rw [IsScalarTower.algebraMap_apply R F E, IsScalarTower.algebraMap_apply R F M,
      ← IsScalarTower.algebraMap_apply F M E]
  obtain ⟨d, hd⟩ := descend_derivation D (algebraMap M E) (algebraMap M E).injective
    (preserve_intermediate D base M)
  have dt' : d (algebraMap R M t) = 0 := by
    apply (algebraMap M E).injective
    rw [hd, ← IsScalarTower.algebraMap_apply, dt, map_zero]
  have base' (r : R) : d (algebraMap R M r) ∈ Set.range (algebraMap R M) := by
    obtain ⟨s, hs⟩ := base r
    refine ⟨s, (algebraMap M E).injective ?_⟩
    rw [hd, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hs]
  let y : M := IntermediateField.AdjoinSimple.gen F z
  have hy : IsIntegral R y := (isIntegral_algebraMap_iff (B := E)).mp hz
  have hi := finite_integral_derivative (F := F) v d t ht dt' base' y hy
  have he : IsIntegral R (algebraMap M E (d y)) := hi.algebraMap
  rw [hd] at he
  exact he

end ThreePlane.Place
