module

public import ThreeGlobal.DualInertiaTransport
public import ThreeGlobal.DualActions
public import ThreeGlobal.DualSpecial
public import ThreeGlobal.Every

/-!
# The dual flag cell and its divisorial inertia

The same lift that identifies both permutation actions transports
inertia over each divisor, with the center given by the polynomial
chart automorphism. The center moves by an involution even though
the lift to the algebraic closure need not have order two.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Duality

open AlgebraicGeometry ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover
open ThreePlane.Place ThreePlane.Trait MvPolynomial

variable (K : Type) [Field K] {ι : Type} {k n m : ℕ} {a : ι → Fin k → ℕ}

/-- The center of a reduction after the chart involution. -/
def dualCenter (b : Spec ↧(CellRing K ι n)) : Spec ↧(CellRing K ι n) :=
  Spec.map (CommRingCat.ofHom (chartEquiv K ι n).toRingEquiv.toRingHom) b

theorem dualCenter_asIdeal (b : Spec ↧(CellRing K ι n)) :
    (dualCenter K b).asIdeal =
      b.asIdeal.comap (chartEquiv K ι n).toRingEquiv.toRingHom := rfl

theorem dualCenter_height (b : Spec ↧(CellRing K ι n)) :
    (dualCenter K b).asIdeal.height = b.asIdeal.height :=
  (chartEquiv K ι n).toRingEquiv.height_comap b.asIdeal

theorem dualCenter_dualCenter (b : Spec ↧(CellRing K ι n)) :
    dualCenter K (dualCenter K b) = b := by
  apply PrimeSpectrum.ext
  ext x
  change chartEquiv K ι n (chartEquiv K ι n x) ∈ b.asIdeal ↔ x ∈ b.asIdeal
  rw [chartEquiv_involutive]

/-- The center is the one determined by the actual dual flag coordinates. -/
theorem dualCenter_affine_prime {L : Type} [Field L] [Algebra K L]
    (x : ↥(strictIndices ι n) → L) :
    dualCenter K (affine_prime (aeval (R := K) x).toRingHom) =
      affine_prime (aeval (R := K) (dualPoint K x)).toRingHom := by
  apply PrimeSpectrum.ext
  rw [dualCenter_asIdeal, affine_prime_ideal, affine_prime_ideal, dualPoint_ker]

section Lift

variable (e : CellClosure K ι n ≃ₐ[K] CellClosure K ι n)
    (ψ : (CellClosure K ι n ≃ₐ[CellField K ι n] CellClosure K ι n) ≃*
      (CellClosure K ι n ≃ₐ[CellField K ι n] CellClosure K ι n))
    (he : ∀ p : CellRing K ι n, e (algebraMap (CellRing K ι n) (CellClosure K ι n) p) =
      algebraMap (CellRing K ι n) (CellClosure K ι n) (chartEquiv K ι n p))
    (hψ : ∀ σ x, ψ σ (e x) = e (σ x))

include he hψ

/-- Inertia at any one center is carried to inertia at its dual by the
same conjugation as in the permutation actions. -/
theorem dual_inertia_at_of_lift (b : Spec ↧(CellRing K ι n))
    (σ : CellClosure K ι n ≃ₐ[CellField K ι n] CellClosure K ι n) :
    DivisorialAt (CellRing K ι n) (CellField K ι n) (CellClosure K ι n) b σ ↔
      DivisorialAt (CellRing K ι n) (CellField K ι n) (CellClosure K ι n)
        (dualCenter K b) (ψ.symm σ) := by
  apply divisorialAt_comap_iff (chartEquiv K ι n).toRingEquiv e.toRingEquiv he b
  intro x
  have h := hψ (ψ.symm σ) x
  rw [ψ.apply_symm_apply] at h
  exact h

/-- The inverse conjugation also identifies inertia at dual centers. -/
theorem dual_inertia_at_of_lift_symm (b : Spec ↧(CellRing K ι n))
    (σ : CellClosure K ι n ≃ₐ[CellField K ι n] CellClosure K ι n) :
    DivisorialAt (CellRing K ι n) (CellField K ι n) (CellClosure K ι n) b σ ↔
      DivisorialAt (CellRing K ι n) (CellField K ι n) (CellClosure K ι n)
        (dualCenter K b) (ψ σ) := by
  have h := dual_inertia_at_of_lift K e ψ he hψ (dualCenter K b) (ψ σ)
  rw [dualCenter_dualCenter, ψ.symm_apply_apply] at h
  exact h.symm

theorem dual_inertia_of_lift (σ : CellClosure K ι n ≃ₐ[CellField K ι n] CellClosure K ι n) :
    σ ∈ Inertia K ι n ↔ ψ.symm σ ∈ Inertia K ι n := by
  apply divisorialInertia_conjugate_iff (chartEquiv K ι n).toRingEquiv e.toRingEquiv he
  intro x
  have h := hψ (ψ.symm σ) x
  rw [ψ.apply_symm_apply] at h
  exact h

theorem dual_inertia_of_lift_symm (σ : CellClosure K ι n ≃ₐ[CellField K ι n] CellClosure K ι n) :
    σ ∈ Inertia K ι n ↔ ψ σ ∈ Inertia K ι n := by
  have h := dual_inertia_of_lift K e ψ he hψ (ψ σ)
  rw [ψ.symm_apply_apply] at h
  exact h.symm

end Lift

/-- One twist of the Galois group gives both equivariant bijections
and carries each divisorial inertia condition to the one at the dual
center. Both directions preserve the full set of inertia elements. -/
theorem dual_actions_with_inertia (hn : n = k + m) (ha : ∀ i, Antitone (a i))
    (hb : ∀ i j, a i j ≤ m) :
    let a' := fun i => transpose m (a i)
    let G := CellClosure K ι n ≃ₐ[CellField K ι n] CellClosure K ι n
    let I := DivisorialAt (CellRing K ι n) (CellField K ι n) (CellClosure K ι n)
    ∃ (ψ : G ≃* G)
      (d : ↥(solutions (geometricCell K ι n) a m) ≃ ↥(solutions (geometricCell K ι n) a' k))
      (c : GeoPoints (schubertMap K n m a) (CellClosure K ι n) ≃
        GeoPoints (schubertMap K n k a') (CellClosure K ι n)),
      (∀ σ P, d (geometricAction K n m a σ P) = geometricAction K n k a' (ψ σ) (d P)) ∧
      (∀ σ y, c (incidenceAction K n m a σ y) = incidenceAction K n k a' (ψ σ) (c y)) ∧
      (∀ y, fieldLifts (generic_rows K n k a') (hn.trans (Nat.add_comm _ _)) (c y) =
        d (fieldLifts (generic_rows K n m a) hn y)) ∧
      (∀ b σ, I b σ ↔ I (dualCenter K b) (ψ σ)) ∧
      (∀ b σ, I b σ ↔ I (dualCenter K b) (ψ.symm σ)) ∧
      (∀ σ, σ ∈ Inertia K ι n ↔ ψ σ ∈ Inertia K ι n) ∧
      (∀ σ, σ ∈ Inertia K ι n ↔ ψ.symm σ ∈ Inertia K ι n) := by
  obtain ⟨e, ψ, he, hψ⟩ := lift_coordinates (CellField K ι n) (CellClosure K ι n) (chartEquiv K ι n)
  obtain ⟨d, c, hd, hc, hf⟩ := dual_actions_of_lift K e ψ he hψ hn ha hb
  exact ⟨ψ.symm, d, c, hd, hc, hf, dual_inertia_at_of_lift K e ψ he hψ,
    dual_inertia_at_of_lift_symm K e ψ he hψ, dual_inertia_of_lift K e ψ he hψ,
    dual_inertia_of_lift_symm K e ψ he hψ⟩

end ThreePlane.Duality
