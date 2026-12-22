module

public import Schubert.GenericPoint
public import Schubert.PrimitiveFiber

@[expose] public section

/-!
# Specializations in a local polynomial ring

We use the local ring at the ideal of relations of an arbitrary tuple.
It has an injective generic evaluation and every nonunit is killed by
an evaluation with a principal relation ideal. These form the links
in a chain of specializations used downstairs on the geometric base.
-/

noncomputable section
namespace Schubert.Elimination
open MvPolynomial Derivative

universe u

theorem factor {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] (p : Ideal A) [hp : p.IsPrime]
    {a : A} (ha : a ∈ p) (hn : a ≠ 0) :
    ∃ b : A, Prime b ∧ b ∈ p ∧ b ∣ a := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu => exact (hp.ne_top (Ideal.eq_top_of_isUnit_mem p ha hu)).elim
  | h₃ a b na hb ih =>
    rcases hp.mem_or_mem ha with h | h
    · exact ⟨b,hb,h,dvd_mul_right _ _⟩
    · obtain ⟨c,hc,hcp,hca⟩ := ih h na
      exact ⟨c,hc,hcp,dvd_mul_of_dvd_right hca b⟩

variable {k K τ : Type u} [Field k]

private theorem through_prime (p : Ideal (MvPolynomial τ k)) [p.IsPrime]
    {a : MvPolynomial τ k} (ha : a ∈ p) :
    ∃ (q : Ideal (MvPolynomial τ k)) (_ : q.IsPrime), q ≤ p ∧ a ∈ q ∧
      Principal k (genericCoords q) := by
  suffices aux : ∃ b, (Ideal.span {b} : Ideal (MvPolynomial τ k)).IsPrime ∧ b ∈ p ∧ b ∣ a by
    obtain ⟨b,hb,hbp,hba⟩ := aux
    let q := Ideal.span {b}
    let : q.IsPrime := hb
    refine ⟨q,hb,Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbp), Ideal.mem_span_singleton.mpr hba,
      b, fun f => ?_⟩
    rw [aeval_genericCoords, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  by_cases hz : a = 0
  · exact ⟨0,by rw [Ideal.span_singleton_eq_bot.mpr rfl]; infer_instance,
      p.zero_mem,zero_dvd_iff.mpr hz⟩
  obtain ⟨b,hb,hbp,hba⟩ := factor p ha hz
  exact ⟨b,(Ideal.span_singleton_prime hb.ne_zero).mpr hb,hbp,hba⟩

section Local

variable (p : Ideal (MvPolynomial τ k)) [p.IsPrime]
    (R : Type u) [CommRing R] [Algebra k R] [Algebra (MvPolynomial τ k) R]
    [IsScalarTower k (MvPolynomial τ k) R] [IsLocalization.AtPrime R p]

def axes : τ → R := fun i => algebraMap (MvPolynomial τ k) R (X i)

include p in
theorem cut {r : R} (hr : ¬ IsUnit r) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (φ : R →ₐ[k] E),
      φ r = 0 ∧ Principal k (fun i => φ (axes (τ := τ) (k := k) R i)) := by
  let A := MvPolynomial τ k
  obtain ⟨⟨a,b⟩,eq⟩ := IsLocalization.surj p.primeCompl r
  change r * algebraMap A R b = algebraMap A R a at eq
  have ha : a ∈ p := by
    by_contra h
    have un := IsLocalization.map_units R (⟨a,h⟩ : p.primeCompl)
    change IsUnit (algebraMap A R a) at un
    rw [← eq] at un
    exact hr (isUnit_of_mul_isUnit_left un)
  obtain ⟨q,hq,hqp,haq,hgen⟩ := through_prime p ha
  let E := FractionRing (A ⧸ q)
  let f : A →ₐ[k] E := aeval (genericCoords q)
  have mem (x : A) : f x = 0 ↔ x ∈ q := by
    change aeval (genericCoords q) x = 0 ↔ _
    rw [aeval_genericCoords,IsFractionRing.to_map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem]
  have unit (v : p.primeCompl) : IsUnit (f v) :=
    isUnit_iff_ne_zero.mpr fun e => v.property (hqp ((mem _).mp e))
  let φ : R →ₐ[k] E := IsLocalization.liftAlgHom unit
  have lift (x : A) : φ (algebraMap A R x) = f x := IsLocalization.lift_eq unit x
  refine ⟨E,inferInstance,inferInstance,φ,?_,?_⟩
  · have hh := congrArg φ eq
    rw [map_mul,lift,lift,(mem _).mpr haq] at hh
    exact (mul_eq_zero.mp hh).resolve_right (unit b).ne_zero
  · have he : (fun i => φ (axes (τ := τ) (k := k) R i)) = genericCoords q :=
      funext fun i => (lift (X i)).trans (aeval_X _ i)
    rwa [he]

include p in
theorem generic :
    ∃ (φ : R →ₐ[k] FractionRing (MvPolynomial τ k)),
      Function.Injective φ ∧
      (∀ i, φ (axes (τ := τ) (k := k) R i) = algebraMap (MvPolynomial τ k)
        (FractionRing (MvPolynomial τ k)) (X i)) ∧
      AlgebraicIndependent k (fun i => φ (axes (τ := τ) (k := k) R i)) := by
  let A := MvPolynomial τ k
  let E := FractionRing A
  let f := IsScalarTower.toAlgHom k A E
  have inj : Function.Injective f := IsFractionRing.injective A E
  have unit (v : p.primeCompl) : IsUnit (f v) :=
    isUnit_iff_ne_zero.mpr fun e => v.property
      (by rw [inj (e.trans (map_zero f).symm)]; exact p.zero_mem)
  let φ : R →ₐ[k] E := IsLocalization.liftAlgHom unit
  have lift (x : A) : φ (algebraMap A R x) = f x := IsLocalization.lift_eq unit x
  refine ⟨φ,?_,fun i => lift (X i),?_⟩
  · apply (injective_iff_map_eq_zero φ).mpr
    intro r h
    obtain ⟨⟨a,b⟩,eq⟩ := IsLocalization.surj p.primeCompl r
    change r * algebraMap A R b = algebraMap A R a at eq
    have hh := congrArg φ eq
    rw [map_mul,h,zero_mul,lift] at hh
    have ha := inj (hh.symm.trans (map_zero f).symm)
    have u := IsLocalization.map_units R b
    rw [ha,map_zero] at eq
    exact u.mul_left_eq_zero.mp eq
  · have he : aeval (fun i => φ (axes (τ := τ) (k := k) R i)) = f := by
      rw [aeval_unique f]
      exact congrArg (fun v : τ → E => aeval v) (funext fun i => lift (X i))
    rw [algebraicIndependent_iff_injective_aeval,he]
    exact inj

end Local

variable [Field K] [Algebra k K]

/-- A single local family of tuples containing the specified value, the
generic tuple, and a principal-relation tuple in every nonunit zero set. -/
theorem canonical_axes (k : Type u) [Field k] [Algebra k K] (v : τ → K) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra k R)
      (x : τ → R) (ρ : R →ₐ[k] K), (∀ i, ρ (x i) = v i) ∧
      (∀ r, ρ r ≠ 0 → IsUnit r) ∧
      (∃ (φ : R →ₐ[k] FractionRing (MvPolynomial τ k)),
        Function.Injective φ ∧ (∀ i, φ (x i) = algebraMap (MvPolynomial τ k)
          (FractionRing (MvPolynomial τ k)) (X i)) ∧
        AlgebraicIndependent k (fun i => φ (x i))) ∧
      ∀ r, ¬ IsUnit r → ∃ (E : Type u) (_ : Field E) (_ : Algebra k E)
        (φ : R →ₐ[k] E), φ r = 0 ∧ Principal k (fun i => φ (x i)) := by
  let A := MvPolynomial τ k
  let f : A →ₐ[k] K := aeval v
  let p := RingHom.ker f.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime p
  have unit (s : p.primeCompl) : IsUnit (f s) := isUnit_iff_ne_zero.mpr s.property
  let ρ : R →ₐ[k] K := IsLocalization.liftAlgHom unit
  have lift (a : A) : ρ (algebraMap A R a) = f a := IsLocalization.lift_eq unit a
  refine ⟨R,inferInstance,inferInstance,inferInstance,axes (τ := τ) (k := k) R,ρ,
    fun i => (lift (X i)).trans (aeval_X _ i),?_,generic p R,fun _ => cut p R⟩
  intro r hr
  obtain ⟨⟨a,b⟩,eq⟩ := IsLocalization.surj p.primeCompl r
  change r * algebraMap A R b = algebraMap A R a at eq
  have hh := congrArg ρ eq
  rw [map_mul,lift,lift] at hh
  have ha : a ∈ p.primeCompl := by
    change f a ≠ 0
    rw [← hh]
    exact mul_ne_zero hr (unit b).ne_zero
  have un := IsLocalization.map_units R (⟨a,ha⟩ : p.primeCompl)
  change IsUnit (algebraMap A R a) at un
  rw [← eq] at un
  exact isUnit_of_mul_isUnit_left un

theorem local_axes (k : Type u) [Field k] [Algebra k K] (v : τ → K) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra k R)
      (x : τ → R) (ρ : R →ₐ[k] K), (∀ i, ρ (x i) = v i) ∧
      (∀ r, ρ r ≠ 0 → IsUnit r) ∧
      (∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (φ : R →ₐ[k] E),
        Function.Injective φ ∧ AlgebraicIndependent k (fun i => φ (x i))) ∧
      ∀ r, ¬ IsUnit r → ∃ (E : Type u) (_ : Field E) (_ : Algebra k E)
        (φ : R →ₐ[k] E), φ r = 0 ∧ Principal k (fun i => φ (x i)) := by
  obtain ⟨R,_,_,_,x,ρ,hr,hu,⟨φ,inj,_,ind⟩,hc⟩ := canonical_axes k v
  exact ⟨R,inferInstance,inferInstance,inferInstance,x,ρ,hr,hu,
    ⟨_,inferInstance,inferInstance,φ,inj,ind⟩,hc⟩

end Schubert.Elimination
