module

public import Schubert.LocalAxes
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

/-!
# From an arbitrary zero to an actual generic point of a factor

Work in the local ring of the tuple and map it to the fixed function
field of an irreducible component of the hypersurface through that
tuple. Both maps preserve the chosen base field. Neither algebraic
closure nor a closed point of the polynomial space is required.
-/

noncomputable section
namespace Schubert.Elimination
open MvPolynomial Derivative
universe u
variable (k : Type u) [Field k] {K τ : Type u} [Field K] [Algebra k K]

theorem equation_axes [Fintype τ] (v : τ → K)
    (b : MvPolynomial τ k) (hb : b ≠ 0) (hv : aeval v b = 0) :
    ∃ (q : Ideal (MvPolynomial τ k)) (_ : q.IsPrime), q.height = 1 ∧ b ∈ q ∧
      ∃ (R : Type u) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra k R)
        (x : τ → R) (ρ : R →ₐ[k] K) (φ : R →ₐ[k] FractionRing (MvPolynomial τ k ⧸ q)),
        (∀ i, ρ (x i) = v i) ∧ (∀ r, ρ r ≠ 0 → IsUnit r) ∧
        ∀ i, φ (x i) = genericCoords q i := by
  classical
  let A := MvPolynomial τ k
  let f : A →ₐ[k] K := aeval v
  let p := RingHom.ker f.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨w,hw,hwmem,hd⟩ := factor p (show b ∈ p from hv) hb
  let q := Ideal.span {w}
  let hq : q.IsPrime := (Ideal.span_singleton_prime hw.ne_zero).mpr hw
  have hqp : q ≤ p := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hwmem)
  have ht : q.height = 1 := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hw.ne_zero) hw.not_isUnit
  let R := Localization.AtPrime p
  have unit (s : p.primeCompl) : IsUnit (f s) := isUnit_iff_ne_zero.mpr s.property
  let ρ : R →ₐ[k] K := IsLocalization.liftAlgHom unit
  have lift (a : A) : ρ (algebraMap A R a) = f a := IsLocalization.lift_eq unit a
  let E := FractionRing (A ⧸ q)
  let g : A →ₐ[k] E := aeval (genericCoords q)
  have gunit (s : p.primeCompl) : IsUnit (g s) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply s.property
    apply hqp
    rw [← ker_genericCoords q]
    exact h
  let φ : R →ₐ[k] E := IsLocalization.liftAlgHom gunit
  have eval (a : A) : φ (algebraMap A R a) = g a := IsLocalization.lift_eq gunit a
  refine ⟨q,hq,ht,Ideal.mem_span_singleton.mpr hd,
    R,inferInstance,inferInstance,inferInstance,axes (k := k) (τ := τ) R,ρ,φ,
    fun i => (lift (X i)).trans (aeval_X _ i),?_,fun i => (eval (X i)).trans (aeval_X _ i)⟩
  intro r hr
  obtain ⟨⟨a,d⟩,eq⟩ := IsLocalization.surj p.primeCompl r
  change r * algebraMap A R d = algebraMap A R a at eq
  have hh := congrArg ρ eq
  rw [map_mul,lift,lift] at hh
  have ha : a ∈ p.primeCompl := by
    change f a ≠ 0
    rw [← hh]
    exact mul_ne_zero hr (unit d).ne_zero
  have un := IsLocalization.map_units R (⟨a,ha⟩ : p.primeCompl)
  change IsUnit (algebraMap A R a) at un
  rw [← eq] at un
  exact isUnit_of_mul_isUnit_left un

end Schubert.Elimination
