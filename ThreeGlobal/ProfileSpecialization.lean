module

public import ThreeGlobal.ProfileEntries
public import ThreeGlobal.PairLiftsTensor

/-!
# Specialization of an independent tuple

A generic tuple and an arbitrary tuple of the same shape are the two
images of a tuple over a local ring. This permits specialization through
open coordinate changes, even when the chosen bases use inverses.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Profile
open ThreePlane.Pair MvPolynomial
open scoped nonZeroDivisors

variable {σ K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]

theorem specialize {x : σ → L} (hi : AlgebraicIndependent K x) (y : σ → E) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
      (f : A →ₐ[K] L) (g : A →ₐ[K] E), Function.Injective f ∧ IsLocalHom g ∧
      ∃ z : σ → A, f ∘ z = x ∧ g ∘ z = y := by
  let p := aeval (R := K) x
  let q := aeval (R := K) y
  let A := AtValue q.toRingHom
  let P := RingHom.ker q.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have h : P.primeCompl ≤ (MvPolynomial σ K)⁰ := P.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective p := hi
  have hu (a : P.primeCompl) : IsUnit (p a.val) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hinj).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp (h a.property)))
  let f : A →ₐ[K] L := IsLocalization.liftAlgHom hu
  refine ⟨A, inferInstance, inferInstance, f, localAugment q, ?_, inferInstance,
    (algebraMap (MvPolynomial σ K) A) ∘ X, ?_, ?_⟩
  · apply (IsLocalization.lift_injective_iff (g := p.toRingHom) hu).mpr
    intro a b
    exact (IsLocalization.injective A h).eq_iff.trans hinj.eq_iff.symm
  · funext i
    change (f.toRingHom.comp (algebraMap _ A)) (X i) = x i
    rw [show f.toRingHom.comp (algebraMap _ A) = p.toRingHom from
      IsLocalization.lift_comp (g := p.toRingHom) hu]
    exact aeval_X _ _
  funext i
  change ((localValue q.toRingHom).comp (algebraMap _ A)) (X i) = y i
  rw [localValue_comp]
  exact aeval_X _ _

/-- A canonical independent tuple in a rational function field. -/
theorem free_variables (K σ : Type) [Field K] :
    AlgebraicIndependent K
      ((algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))) ∘ X) := by
  let f := IsScalarTower.toAlgHom K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  have hf : Function.Injective f := IsFractionRing.injective _ _
  exact (algebraicIndependent_X σ K).map (f := f) hf.injOn

end ThreePlane.Profile
