module

public import ThreeBridge.PackedCell

/-!
# A normal domain detecting units by polynomial evaluations

Invert the polynomials which evaluate to units at every test. A single
nonzero test keeps this localization nonzero. Unit detection then extends
from polynomials to all fractions in the localized ring.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

theorem detector {K σ : Type} [Field K]
    (T : ∀ (A : Type) [CommRing A], (MvPolynomial σ K →+* A) → Prop)
    (hne : ∃ (A : Type) (_ : CommRing A) (_ : Nontrivial A) (v : MvPolynomial σ K →+* A),
      T A v) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsIntegrallyClosed D)
      (j : MvPolynomial σ K →+* D),
      (∀ (A : Type) [CommRing A] (v : MvPolynomial σ K →+* A), T A v →
        ∃ f : D →+* A, f.comp j = v) ∧
      ∀ d : D, (∀ (A : Type) [CommRing A] (f : D →+* A),
        T A (f.comp j) → IsUnit (f d)) → IsUnit d := by
  let P := MvPolynomial σ K
  let M : Submonoid P :=
    { carrier := {p | ∀ (A : Type) [CommRing A] (v : P →+* A), T A v → IsUnit (v p)}
      one_mem' := by
        intro A _ v _
        rw [map_one]
        exact isUnit_one
      mul_mem' := by
        intro x y hx hy A _ v hv
        rw [map_mul]
        exact (hx A v hv).mul (hy A v hv) }
  have hM : M ≤ nonZeroDivisors P := by
    apply le_nonZeroDivisors_of_noZeroDivisors
    intro h
    obtain ⟨A, _, _, v, hv⟩ := hne
    exact (h A v hv).ne_zero (map_zero v)
  let D := Localization M
  let j := algebraMap P D
  have fac (A : Type) [CommRing A] (v : P →+* A) (hv : T A v) :
      ∃ f : D →+* A, f.comp j = v := by
    have hu (s : M) : IsUnit (v s.val) := s.property A v hv
    exact ⟨IsLocalization.lift hu, IsLocalization.lift_comp hu⟩
  refine ⟨D, inferInstance, IsLocalization.isDomain_of_le_nonZeroDivisors D hM,
    isIntegrallyClosed_of_isLocalization D M hM, j, fac, ?_⟩
  intro d hd
  obtain ⟨⟨x,s⟩, hs⟩ := IsLocalization.surj M d
  change d * j s.val = j x at hs
  have hx : x ∈ M := by
    intro A _ v hv
    obtain ⟨f, rfl⟩ := fac A v hv
    rw [RingHom.comp_apply, ← hs, map_mul]
    exact (hd A f hv).mul ((IsLocalization.map_units D s).map f)
  apply isUnit_of_mul_isUnit_left (y := j s.val)
  rw [hs]
  exact IsLocalization.map_units D (⟨x,hx⟩ : M)

end ThreePlane.Bridge
