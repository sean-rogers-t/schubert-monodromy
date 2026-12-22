module

public import Schubert.PenAvoidPivot

@[expose] public section

/-! # From scheme opens to polynomial conditions on raw frames

Choose a principal chart for the input planes. Pull back the open to
this affine chart, then clear one denominator to obtain a polynomial
in the original frame entries.
-/

noncomputable section
namespace Schubert.PenAvoid
open CategoryTheory AlgebraicGeometry MvPolynomial FrameMap FrameInputs
open Global Intrinsic Relative IsLocalRing

universe u
variable {k K R α β ι : Type u} [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra k R]

/-- A principal open of a localization gives an ordinary principal open
of the original ring after multiplying the numerator by the denominator. -/
theorem shrink_away (P : R) (U : (Spec ↧(Localization.Away P)).Opens)
    (ξ : Localization.Away P →ₐ[k] K)
    (h : Spec.map (CommRingCat.ofHom ξ.toRingHom) (closedPoint K) ∈ U) :
    ∃ Q : R, ξ (algebraMap R (Localization.Away P) Q) ≠ 0 ∧
      ∀ (E : Type u) [Field E] [Algebra k E] (φ : Localization.Away P →ₐ[k] E),
        φ (algebraMap R (Localization.Away P) Q) ≠ 0 →
        Spec.map (CommRingCat.ofHom φ.toRingHom) (closedPoint E) ∈ U := by
  let A := Localization.Away P
  obtain ⟨_,⟨r,rfl⟩,hr,le⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A)).isOpen_iff.mp
    U.isOpen _ h
  obtain ⟨n,Q,eq⟩ := IsLocalization.Away.surj P r
  have hξ : ξ r ≠ 0 := fun he => hr (show ¬ IsUnit (ξ r) from by simp [he])
  refine ⟨Q,?_,?_⟩
  · rw [← eq,map_mul]
    exact mul_ne_zero hξ ((IsLocalization.Away.algebraMap_pow_isUnit P n).map ξ).ne_zero
  intro E _ _ φ hn
  rw [← eq,map_mul] at hn
  apply le
  exact fun he => he (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn))

variable [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

def FrameIn (U : (Base k α β a).Opens) (y : TgtIdx α β a → K) : Prop :=
  ∃ inj : ∀ i, Function.Injective (frame ((tEquiv (a := a)).symm y) i),
    input k (a := a) (inputPoints ((tEquiv (a := a)).symm y) inj) (closedPoint K) ∈ U

/-- Full frames representing inputs in a fixed scheme open form a union of
principal opens defined over the same field. -/
theorem spread (hk : 0 < Fintype.card α) (U : (Base k α β a).Opens)
    (y : TgtIdx α β a → K) (hy : FrameIn U y) :
    ∃ p : MvPolynomial (TgtIdx α β a) k, aeval y p ≠ 0 ∧
      ∀ (E : Type u) [Field E] [Algebra k E] (z : TgtIdx α β a → E),
        aeval z p ≠ 0 → FrameIn U z := by
  obtain ⟨inj,mem⟩ := hy
  obtain ⟨P,hP,D,hD⟩ := frame_chart (k := k) hk y inj
  let R := MvPolynomial (TgtIdx α β a) k
  let A := Localization.Away P
  let W := input k (a := a) D ⁻¹ᵁ U
  let ξ : A →ₐ[k] K := IsLocalization.Away.liftAlgHom P
    (f := aeval y) (isUnit_iff_ne_zero.mpr hP)
  have lift (r : R) : ξ (algebraMap R A r) = aeval y r :=
    IsLocalization.Away.lift_eq P (g := (aeval y : R →ₐ[k] K).toRingHom)
      (isUnit_iff_ne_zero.mpr hP) r
  have hx : Spec.map (CommRingCat.ofHom ξ.toRingHom) (closedPoint K) ∈ W := by
    obtain ⟨j,hj⟩ := hD K y ξ lift
    change (Spec.map (CommRingCat.ofHom ξ.toRingHom) ≫ input k (a := a) D) (closedPoint K) ∈ U
    rw [input_natural,hj]
    exact mem
  obtain ⟨Q,hQ,good⟩ := shrink_away P W ξ hx
  refine ⟨P * Q,by rw [map_mul,← lift Q]; exact mul_ne_zero hP hQ,?_⟩
  intro E _ _ z hn
  rw [map_mul] at hn
  have hu := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn)
  let φ : A →ₐ[k] E := IsLocalization.Away.liftAlgHom P (f := aeval z) hu
  have ev (r : R) : φ (algebraMap R A r) = aeval z r :=
    IsLocalization.Away.lift_eq P (g := (aeval z : R →ₐ[k] E).toRingHom) hu r
  obtain ⟨j,hj⟩ := hD E z φ ev
  have hg := good E φ (by rw [ev]; exact right_ne_zero_of_mul hn)
  change (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ input k (a := a) D) (closedPoint E) ∈ U at hg
  rw [input_natural,hj] at hg
  exact ⟨j,hg⟩

end Schubert.PenAvoid
