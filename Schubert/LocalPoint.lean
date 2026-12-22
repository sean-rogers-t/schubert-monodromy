module

public import Schubert.OrderLocal

@[expose] public section

/-!
# The universal property of the local ring at a point

A map reducing to the specified point factors uniquely through the local
ring of the slice exactly when it kills the slice equations. The only
condition on the reduction map is that elements with nonzero reduction
are units.
-/

namespace Schubert.Jet

variable {A K R : Type*} [CommRing A] [Field K] [CommRing R]
  (E : A →+* K) (I : Ideal A) (hI : I ≤ RingHom.ker E)

/-- Maps from the local ring are determined by the original coordinates. -/
theorem local_ext {φ ψ : LocalRingAt E I hI →+* R}
    (h : ∀ p, φ (localMap E I hI p) = ψ (localMap E I hI p)) : φ = ψ := by
  apply IsLocalization.ringHom_ext (pointIdeal E I hI).primeCompl
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext h

/-- A lift of the point into a test ring factors through the local ring
if and only if the lift satisfies the equations. -/
theorem local_lift_iff (ρ : R →+* K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (φ : A →+* R) (eq : ∀ p, ρ (φ p) = E p) :
    I ≤ RingHom.ker φ ↔
      ∃! ψ : LocalRingAt E I hI →+* R, ∀ p, ψ (localMap E I hI p) = φ p := by
  constructor
  · intro h
    let g := Ideal.Quotient.lift I φ (fun _ hp ↦ h hp)
    have units : ∀ y : (pointIdeal E I hI).primeCompl, IsUnit (g y.val) := by
      rintro ⟨y, hy⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply hρ
      change ρ (φ p) ≠ 0
      rw [eq]
      exact hy
    have lift (p : A) :
        IsLocalization.lift units (localMap E I hI p) = φ p :=
      IsLocalization.lift_eq units (Ideal.Quotient.mk I p)
    exact ⟨IsLocalization.lift units, lift,
      fun ψ hψ ↦ local_ext E I hI (fun p ↦ (hψ p).trans (lift p).symm)⟩
  · rintro ⟨ψ, hψ, _⟩ p hp
    rw [RingHom.mem_ker, ← hψ, localMap, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero, map_zero]

end Schubert.Jet
