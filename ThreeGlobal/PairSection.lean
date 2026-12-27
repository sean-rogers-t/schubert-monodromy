module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Regularity along the zero section of a linear presentation

Consider a polynomial algebra modulo homogeneous linear forms, at a prime
containing all the variables. If its local ring is a domain of dimension
at most one, it is regular whenever the local ring of the zero section is
regular. There is no constant-rank hypothesis on the coefficient matrix.

The key case is a nonzero coordinate in the local ring. Its image vanishes
on the zero section, which must then be a field. Projecting the coordinates
linearly onto that coordinate gives a ring endomorphism by homogeneity.
Its kernel is prime and misses an element of the maximal ideal, so it is
zero. The projection is thus the identity, and that coordinate generates
the maximal ideal.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Pair

open IsLocalRing MvPolynomial

section Local

variable {R B : Type*} [CommRing R] [CommRing B] [IsDomain R] [IsLocalRing R]
    [Ring.KrullDimLE 1 R]

private theorem ker_eq_maximal [IsDomain B] (e : R →+* B) (h : ¬ Function.Injective e) :
    RingHom.ker e = maximalIdeal R :=
  eq_maximalIdeal (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹Ring.KrullDimLE 1 R› _
    ((RingHom.injective_iff_ker_eq_bot e).not.mp h) (RingHom.ker_isPrime e))

/-- A domain quotient of a local domain of dimension at most one
is either the original ring or a field. -/
theorem section_dichotomy [IsDomain B] (e : R →+* B) (he : Function.Surjective e) :
    Function.Bijective e ∨ (RingHom.ker e = maximalIdeal R ∧ IsField B) := by
  by_cases h : Function.Injective e
  · exact Or.inl ⟨h, he⟩
  have hm := ker_eq_maximal e h
  have hf : IsField (R ⧸ RingHom.ker e) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (by rw [hm]; infer_instance)
  exact Or.inr ⟨hm, MulEquiv.isField hf (RingHom.quotientKerEquivOfSurjective he).symm.toMulEquiv⟩

/-- For a regular domain quotient, a positive-dimensional quotient already
identifies the local ring with the regular quotient. -/
theorem quotient_dichotomy (J : Ideal R) [IsDomain (R ⧸ J)] [IsRegularLocalRing (R ⧸ J)] :
    (J = ⊥ ∧ IsRegularLocalRing R) ∨ IsField (R ⧸ J) := by
  rcases section_dichotomy (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective with h | h
  · have hJ : RingHom.ker (Ideal.Quotient.mk J) = J :=
      Ideal.ext fun _ => RingHom.mem_ker.trans Ideal.Quotient.eq_zero_iff_mem
    left
    exact ⟨hJ.symm.trans ((RingHom.injective_iff_ker_eq_bot _).mp h.1),
      IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective _ h).symm⟩
  exact Or.inr h.2

variable {ι : Type*} [Algebra B R]

/-- An algebra with a linear presentation at its zero section. The second
condition expresses the elementary consequence of the linear equations
that applying a linear operator to the coordinates preserves the equations.
Requiring their new values to vanish on the zero section keeps denominators
invertible after localization. -/
structure LinearSection (e : R →+* B) (z : ι → R) : Prop where
  retract : Function.LeftInverse e (algebraMap B R)
  vanish : ∀ i, e (z i) = 0
  generate : ∀ J : Ideal R, (∀ i, z i ∈ J) → RingHom.ker e ≤ J
  substitute : ∀ F : R →ₗ[B] R, (∀ i, e (F (z i)) = 0) →
    ∃ T : R →+* R, (∀ b, T (algebraMap B R b) = algebraMap B R b) ∧ ∀ i, T (z i) = F (z i)

variable {e : R →+* B} {z : ι → R}

/-- If one coordinate survives in the local ring, that very coordinate
generates its maximal ideal. -/
theorem LinearSection.generator (h : LinearSection e z) (j : ι) (hj : z j ≠ 0) :
    IsField B ∧ maximalIdeal R = Ideal.span {z j} := by
  have : IsDomain B := h.retract.injective.isDomain (algebraMap B R)
  rcases section_dichotomy e h.retract.surjective with he | ⟨hm, hf⟩
  · exact (hj (he.1 ((h.vanish j).trans (map_zero e).symm))).elim
  refine ⟨hf, ?_⟩
  let := hf.toField
  obtain ⟨f, hfj⟩ := Module.Projective.exists_dual_eq_one B hj
  obtain ⟨T, hT, hTz⟩ := h.substitute (f.smulRight (z j)) (fun i => by
    rw [LinearMap.smulRight_apply, Algebra.smul_def, map_mul, h.vanish, mul_zero])
  have htj : T (z j) = z j := by
    rw [hTz, LinearMap.smulRight_apply, hfj, one_smul]
  have hij : Function.Injective T := by
    by_contra hn
    have ht : z j ∈ RingHom.ker T := by
      rw [ker_eq_maximal T hn, ← hm, RingHom.mem_ker, h.vanish]
    exact hj (htj.symm.trans (RingHom.mem_ker.mp ht))
  rw [← hm]
  refine le_antisymm (h.generate _ fun i => ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (h.vanish j)))
  apply Ideal.mem_span_singleton.mpr
  refine ⟨algebraMap B R (f (z i)), hij ?_⟩
  rw [hTz, LinearMap.smulRight_apply, Algebra.smul_def, map_mul, htj, hT, mul_comm]

/-- A principal maximal ideal on the zero section suffices. In particular
the local ring need not be assumed Noetherian in advance. -/
theorem LinearSection.principal [IsLocalRing B] (h : LinearSection e z)
    (hp : (maximalIdeal B).IsPrincipal) : IsPrincipalIdealRing R := by
  apply IsPrincipalIdealRing.of_prime_ne_bot
  intro I hI hn
  rw [eq_maximalIdeal (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp
    ‹Ring.KrullDimLE 1 R› I hn hI)]
  by_cases h0 : ∀ i, z i = 0
  · have hi : Function.Injective e := (RingHom.injective_iff_ker_eq_bot e).mpr
      (bot_unique (h.generate ⊥ fun i => by rw [h0]; exact zero_mem _))
    let u := (RingEquiv.ofBijective e ⟨hi, h.retract.surjective⟩).symm
    obtain ⟨b, hb⟩ := (Submodule.isPrincipal_iff _).mp hp
    change maximalIdeal B = Ideal.span {b} at hb
    rw [← map_ringEquiv_maximalIdeal u, hb, Ideal.map_span, Set.image_singleton]
    exact (Submodule.isPrincipal_iff _).mpr ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := not_forall.mp h0
  exact (Submodule.isPrincipal_iff _).mpr ⟨_, (h.generator j hj).2⟩

omit [IsLocalRing R] in
/-- A regular local domain of dimension at most one is a principal ideal ring. -/
theorem principal_of_regular [IsRegularLocalRing R] : IsPrincipalIdealRing R := by
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 1 6).mpr
  have hd := Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 R)
  rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance, Nat.cast_one,
    Nat.cast_le_one] at hd
  exact hd

/-- Local regularity of the zero section implies regularity of the total
space in dimension at most one under the local domain hypothesis. -/
theorem LinearSection.regular [IsRegularLocalRing B] (h : LinearSection e z) :
    IsRegularLocalRing R := by
  have : IsDomain B := h.retract.injective.isDomain (algebraMap B R)
  have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr
    ((ringKrullDim_le_of_surjective e h.retract.surjective).trans
      (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 R)))
  have : IsPrincipalIdealRing B := principal_of_regular
  have : IsPrincipalIdealRing R := h.principal (IsPrincipalIdealRing.principal _)
  infer_instance

end Local

section Presentation

variable {D ι κ : Type*} [CommRing D] [Fintype ι] (a : κ → ι → D)

/-- Each row of the coefficient matrix gives a homogeneous linear equation. -/
def linearIdeal : Ideal (MvPolynomial ι D) :=
  Ideal.span (Set.range fun j => ∑ i, MvPolynomial.C (a j i) * X i)

/-- The coordinate ring of the linear presentation before localization. -/
abbrev PairRing := MvPolynomial ι D ⧸ linearIdeal a

/-- The image of one variable in the linear presentation. -/
def var (i : ι) : PairRing a := Ideal.Quotient.mk _ (X i)

/-- The defining relations hold in the quotient. -/
theorem pair_relation (j : κ) :
    ∑ i, algebraMap D (PairRing a) (a j i) * var a i = 0 := by
  have h : (∑ i, MvPolynomial.C (a j i) * X i) ∈ linearIdeal a :=
    Ideal.subset_span ⟨j, rfl⟩
  have hh := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_sum] at hh
  simp only [map_mul] at hh
  exact hh

variable {S : Type*} [CommRing S]

/-- Constants and coordinates determine a ring map from the presentation. -/
theorem pair_ring_ext {f g : PairRing a →+* S}
    (hc : ∀ d, f (algebraMap D _ d) = g (algebraMap D _ d))
    (hz : ∀ i, f (var a i) = g (var a i)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  exact MvPolynomial.ringHom_ext hc hz

/-- Every solution of the linear system defines a ring map. -/
theorem exists_pair_map (u : D →+* S) (y : ι → S)
    (hy : ∀ j, ∑ i, u (a j i) * y i = 0) :
    ∃ f : PairRing a →+* S, (∀ d, f (algebraMap D _ d) = u d) ∧ ∀ i, f (var a i) = y i := by
  have h : linearIdeal a ≤ RingHom.ker (eval₂Hom u y) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sum]
    simp only [map_mul, eval₂Hom_C, eval₂Hom_X', hy]
  refine ⟨Ideal.Quotient.lift _ (eval₂Hom u y) (fun x hx => RingHom.mem_ker.mp (h hx)), ?_, ?_⟩
  · intro d
    exact eval₂Hom_C u y d
  · intro i
    exact eval₂Hom_X' u y i

end Presentation

section Point

variable {D ι κ : Type*} [CommRing D] [Fintype ι] (a : κ → ι → D)
    (P : Ideal (PairRing a)) [P.IsPrime]

/-- The zero section specializes to the contraction of the given prime. -/
private theorem exists_zero_section (hz : ∀ i, var a i ∈ P) :
    ∃ g : PairRing a →+* D, (∀ d, g (algebraMap D _ d) = d) ∧ (∀ i, g (var a i) = 0) ∧
      ∀ y : P.primeCompl, g y ∈ (P.comap (algebraMap D (PairRing a))).primeCompl := by
  obtain ⟨g, hc, hg⟩ := exists_pair_map a (RingHom.id D) (fun _ => 0) (by simp)
  refine ⟨g, hc, hg, fun y hy => y.property ?_⟩
  let q := Ideal.Quotient.mk P
  have he : q = (q.comp (algebraMap D (PairRing a))).comp g := by
    refine pair_ring_ext a (S := PairRing a ⧸ P) (f := q) (fun d => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply, hc, RingHom.id_apply]
      rfl
    · rw [RingHom.comp_apply, hg, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hz i)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q y = 0
  rw [he]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hy

variable (B R : Type*) [CommRing B] [CommRing R]
    [Algebra D B] [IsLocalization.AtPrime B (P.comap (algebraMap D (PairRing a)))]
    [Algebra (PairRing a) R] [IsLocalization.AtPrime R P]

/-- At a prime on the zero section, the local ring carries the indicated
linear presentation over the local ring of the zero section. Both rings
may be arbitrary models of their respective localizations. -/
theorem linear_section_at_pair (hz : ∀ i, var a i ∈ P) :
    ∃ (_ : Algebra B R) (e : R →+* B),
      LinearSection e (fun i => algebraMap (PairRing a) R (var a i)) := by
  let p := P.comap (algebraMap D (PairRing a))
  let r := algebraMap (PairRing a) R
  let u := algebraMap D B
  let c := algebraMap D (PairRing a)
  have : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B p
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  obtain ⟨g, hc, hg, hgp⟩ := exists_zero_section a P hz
  have hu (y : P.primeCompl) : IsUnit ((u.comp g) y) :=
    IsLocalization.map_units B (⟨g y, hgp y⟩ : p.primeCompl)
  let e : R →+* B := IsLocalization.lift hu
  have her (y : PairRing a) : e (r y) = u (g y) := IsLocalization.lift_eq hu y
  have hs (y : p.primeCompl) : IsUnit ((r.comp c) y) :=
    IsLocalization.map_units R (⟨c y, y.property⟩ : P.primeCompl)
  let s : B →+* R := IsLocalization.lift hs
  let := s.toAlgebra
  have hsu (d : D) : algebraMap B R (u d) = r (c d) := IsLocalization.lift_eq hs d
  have hes : Function.LeftInverse e (algebraMap B R) := by
    have he : e.comp (algebraMap B R) = RingHom.id B := by
      apply IsLocalization.ringHom_ext p.primeCompl
      refine RingHom.ext fun d => ?_
      change e (algebraMap B R (u d)) = u d
      rw [hsu, her, hc]
    exact fun b => DFunLike.congr_fun he b
  have : IsLocalHom e := IsLocalHom.of_surjective e hes.surjective
  have hz0 (i : ι) : e (r (var a i)) = 0 := by rw [her, hg, map_zero]
  refine ⟨inferInstance, e, hes, hz0, ?_, ?_⟩
  · intro J hJ
    let q := Ideal.Quotient.mk J
    have he : q = (q.comp (algebraMap B R)).comp e := by
      apply IsLocalization.ringHom_ext P.primeCompl
      refine pair_ring_ext a (fun d => ?_) (fun i => ?_)
      · change q (r (c d)) = q (algebraMap B R (e (r (c d))))
        rw [her, hc, hsu]
      · change q (r (var a i)) = q (algebraMap B R (e (r (var a i))))
        rw [hz0, map_zero, map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJ i)
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    rw [he, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  · intro F hF
    have hy (j : κ) : ∑ i, (r.comp c) (a j i) * F (r (var a i)) = 0 := by
      have hr : ∑ i, u (a j i) • r (var a i) = 0 := by
        simp only [Algebra.smul_def, hsu]
        simpa only [map_sum, map_mul, map_zero] using congrArg r (pair_relation a j)
      have hh := congrArg F hr
      simp only [map_sum, map_smul, map_zero] at hh
      simpa only [Algebra.smul_def, hsu, RingHom.comp_apply] using hh
    obtain ⟨f, hf, hfz⟩ := exists_pair_map a (r.comp c) (fun i => F (r (var a i))) hy
    have hef : e.comp f = e.comp r := by
      refine pair_ring_ext a (fun d => ?_) (fun i => ?_)
      · rw [RingHom.comp_apply, hf]
        rfl
      · rw [RingHom.comp_apply, hfz, RingHom.comp_apply, hz0]
        exact hF i
    have huf (y : P.primeCompl) : IsUnit (f y) := by
      apply (isUnit_map_iff e _).mp
      change IsUnit ((e.comp f) y)
      rw [hef]
      exact (IsLocalization.map_units R y).map e
    let T : R →+* R := IsLocalization.lift huf
    have hTr (y : PairRing a) : T (r y) = f y := IsLocalization.lift_eq huf y
    have hTs : T.comp (algebraMap B R) = algebraMap B R := by
      apply IsLocalization.ringHom_ext p.primeCompl
      refine RingHom.ext fun d => ?_
      change T (algebraMap B R (u d)) = algebraMap B R (u d)
      rw [hsu, hTr, hf]
      rfl
    exact ⟨T, fun b => DFunLike.congr_fun hTs b, fun i => (hTr _).trans (hfz i)⟩

end Point

section Regularity

variable {D ι κ : Type*} [CommRing D] [Fintype ι] (a : κ → ι → D)
    (P : Ideal (PairRing a)) [P.IsPrime]

/-- A principal maximal ideal in the coefficient stalk gives a principal
ideal ring at the pair. -/
theorem principal_at_pair_of_principal [IsDomain (Localization.AtPrime P)]
    [Ring.KrullDimLE 1 (Localization.AtPrime P)] (hz : ∀ i, var a i ∈ P)
    (hp : (maximalIdeal (Localization.AtPrime (P.comap (algebraMap D (PairRing a))))).IsPrincipal) :
    IsPrincipalIdealRing (Localization.AtPrime P) := by
  obtain ⟨_, _, h⟩ := linear_section_at_pair a P
    (Localization.AtPrime (P.comap (algebraMap D (PairRing a)))) (Localization.AtPrime P) hz
  exact h.principal hp

variable [IsRegularLocalRing (Localization.AtPrime (P.comap (algebraMap D (PairRing a))))]

/-- A linear presentation over a regular coefficient stalk is regular at
any point on the zero section whose stalk is a domain of dimension at
most one. This version accepts any model of the local ring. -/
theorem regular_of_localization_at_pair (R : Type*) [CommRing R] [Algebra (PairRing a) R]
    [IsLocalization.AtPrime R P] [IsDomain R] [Ring.KrullDimLE 1 R]
    (hz : ∀ i, var a i ∈ P) : IsRegularLocalRing R := by
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  obtain ⟨_, _, h⟩ := linear_section_at_pair a P
    (Localization.AtPrime (P.comap (algebraMap D (PairRing a)))) R hz
  exact h.regular

variable [IsDomain (Localization.AtPrime P)] [Ring.KrullDimLE 1 (Localization.AtPrime P)]

/-- Regularity of the pair stalk in codimension at most one. -/
theorem regular_at_pair (hz : ∀ i, var a i ∈ P) :
    IsRegularLocalRing (Localization.AtPrime P) :=
  regular_of_localization_at_pair a P _ hz

/-- In particular the maximal ideal of the pair stalk is principal. -/
theorem principal_at_pair (hz : ∀ i, var a i ∈ P) :
    (maximalIdeal (Localization.AtPrime P)).IsPrincipal := by
  have := regular_at_pair a P hz
  have : IsPrincipalIdealRing (Localization.AtPrime P) :=
    principal_of_regular (R := Localization.AtPrime P)
  exact IsPrincipalIdealRing.principal _

end Regularity

section Normal

variable {D ι κ : Type*} [CommRing D] [IsDomain D] [IsNoetherianRing D] [IsIntegrallyClosed D]
    [Fintype ι] (a : κ → ι → D) (P : Ideal (PairRing a)) [P.IsPrime]
    [IsDomain (Localization.AtPrime P)] [Ring.KrullDimLE 1 (Localization.AtPrime P)]

/-- A normal Noetherian coefficient domain suffices, since its stalk is
a quotient of a domain of dimension at most one. This applies in particular
to a polynomial ring in finitely many free coordinates over a field. -/
theorem principal_at_pair_of_normal (hz : ∀ i, var a i ∈ P) :
    IsPrincipalIdealRing (Localization.AtPrime P) := by
  let p := P.comap (algebraMap D (PairRing a))
  let B := Localization.AtPrime p
  obtain ⟨_, e, h⟩ := linear_section_at_pair a P B (Localization.AtPrime P) hz
  have hd : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr
    ((ringKrullDim_le_of_surjective e h.retract.surjective).trans
      (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 (Localization.AtPrime P))))
  have hp : IsPrincipalIdealRing B := by
    apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain B).out 1 4).mpr
    refine ⟨isIntegrallyClosed_of_isLocalization B p.primeCompl p.primeCompl_le_nonZeroDivisors, ?_⟩
    intro I hn hi
    exact eq_maximalIdeal (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hd I hn hi)
  exact h.principal (IsPrincipalIdealRing.principal _)

/-- Regularity along the zero section over a normal Noetherian domain. -/
theorem regular_at_pair_of_normal (hz : ∀ i, var a i ∈ P) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have := principal_at_pair_of_normal a P hz
  infer_instance

end Normal

end ThreePlane.Pair
