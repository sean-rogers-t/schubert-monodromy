module

public import Schubert.PrincipalFrames
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section

/-! # Changing residue field and bounding the local frame space

Factor a local map to a field as a flat local extension followed by
a surjection. Separately, a tuple with one relation ideal generator
gives a factorization through a local ring of dimension at most one.
-/

noncomputable section
namespace Schubert.Elimination
open MvPolynomial IsLocalRing
universe u
variable {k R K τ : Type u} [Field k] [CommRing R] [Field K]

/-- Adjoin one formal parameter for each scalar, then localize at the
specified evaluation. The original ring can have arbitrary nilpotents. -/
theorem surjective_extension (ρ : R →+* K) [IsLocalHom ρ] :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsLocalRing S) (i : R →+* S) (σ : S →+* K),
      i.Flat ∧ IsLocalHom i ∧ σ.comp i = ρ ∧ Function.Surjective σ ∧
      ∀ r, σ r ≠ 0 → IsUnit r := by
  let P := MvPolynomial K R
  let f : P →+* K := eval₂Hom ρ id
  let p := RingHom.ker f
  let : p.IsPrime := RingHom.ker_isPrime _
  let S := Localization.AtPrime p
  let i := (algebraMap P S).comp (algebraMap R P)
  have unit (s : p.primeCompl) : IsUnit (f s) := isUnit_iff_ne_zero.mpr s.property
  let σ : S →+* K := IsLocalization.lift unit
  have lift (t : P) : σ (algebraMap P S t) = f t := IsLocalization.lift_eq unit t
  have fac : σ.comp i = ρ :=
    RingHom.ext fun r => (lift _).trans (eval₂Hom_C ρ id r)
  refine ⟨S,inferInstance,inferInstance,i,σ,?_,?_,fac,?_,?_⟩
  · apply RingHom.Flat.comp
    · exact RingHom.flat_algebraMap_iff.mpr inferInstance
    · exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S p.primeCompl)
  · refine ⟨fun r hr => isUnit_of_map_unit ρ r ?_⟩
    rw [← fac]
    exact hr.map σ
  · exact fun x => ⟨algebraMap P S (X x),(lift _).trans (eval₂Hom_X' ρ id x)⟩
  · intro r hr
    obtain ⟨⟨a,b⟩,eq⟩ := IsLocalization.surj p.primeCompl r
    change r * algebraMap P S b = algebraMap P S a at eq
    have ha : a ∈ p.primeCompl := by
      change f a ≠ 0
      rw [← lift, ← eq, map_mul, lift]
      exact mul_ne_zero hr (unit b).ne_zero
    have un := IsLocalization.map_units S (⟨a,ha⟩ : p.primeCompl)
    change IsUnit (algebraMap P S a) at un
    rw [← eq] at un
    exact isUnit_of_mul_isUnit_left un

variable [Algebra k R] [Algebra k K] [Finite τ]

/-- The tuple over the test ring factors through the polynomial ring
localized at the vanishing ideal of its specialization. -/
theorem principal_factor (ρ : R →ₐ[k] K) (hu : ∀ r, ρ r ≠ 0 → IsUnit r)
    (x : τ → R) (h : Principal k (ρ ∘ x)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsLocalRing A) (_ : Algebra k A)
      (φ : A →ₐ[k] R) (z : τ → A), φ ∘ z = x ∧
      (∀ r, ρ (φ r) ≠ 0 → IsUnit r) ∧ (maximalIdeal A).height ≤ 1 := by
  let P := MvPolynomial τ k
  let f : P →ₐ[k] R := aeval x
  let p := RingHom.ker (ρ.comp f).toRingHom
  let : p.IsPrime := RingHom.ker_isPrime _
  let A := Localization.AtPrime p
  have unit (s : p.primeCompl) : IsUnit (f s) := hu _ s.property
  let φ : A →ₐ[k] R := IsLocalization.liftAlgHom unit
  have lift (t : P) : φ (algebraMap P A t) = f t := IsLocalization.lift_eq unit t
  refine ⟨A,inferInstance,inferInstance,inferInstance,φ,fun i => algebraMap P A (X i),
    funext fun i => (lift _).trans (aeval_X x i),?_,?_⟩
  · intro r hr
    obtain ⟨⟨a,b⟩,eq⟩ := IsLocalization.surj p.primeCompl r
    change r * algebraMap P A b = algebraMap P A a at eq
    have ha : a ∈ p.primeCompl := by
      change ρ (f a) ≠ 0
      rw [← lift,← eq,map_mul,lift,map_mul]
      exact mul_ne_zero hr ((unit b).map ρ).ne_zero
    have un := IsLocalization.map_units A (⟨a,ha⟩ : p.primeCompl)
    change IsUnit (algebraMap P A a) at un
    rw [← eq] at un
    exact isUnit_of_mul_isUnit_left un
  · obtain ⟨g,hg⟩ := h
    have eq : p = Ideal.span {g} := by
      ext r
      change (ρ.comp (aeval x)) r = 0 ↔ _
      rw [comp_aeval,Ideal.mem_span_singleton]
      exact hg r
    rw [← IsLocalization.height_under p.primeCompl,
      IsLocalization.AtPrime.under_maximalIdeal A p,eq]
    exact Ideal.height_span_singleton_le_one
      (fun h => Ideal.IsPrime.ne_top (I := p) inferInstance (eq.trans
        (Ideal.span_singleton_eq_top.mpr h)))

end Schubert.Elimination
