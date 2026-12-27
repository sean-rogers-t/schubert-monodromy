module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# A change of coordinates on the generic field

Lift the base automorphism through a fraction field and an algebraic
closure. The lift conjugates the absolute Galois group. It need not
itself belong to that group or have order two.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Duality

section Conjugation

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private theorem inverse_over (u : F ≃+* F) (e : E ≃+* E)
    (he : ∀ x : F, e (algebraMap F E x) = algebraMap F E (u x)) (x : F) :
    e.symm (algebraMap F E x) = algebraMap F E (u.symm x) := by
  apply e.injective
  rw [e.apply_symm_apply, he, u.apply_symm_apply]

private def conjugateAut (u : F ≃+* F) (e : E ≃+* E)
    (he : ∀ x : F, e (algebraMap F E x) = algebraMap F E (u x))
    (σ : E ≃ₐ[F] E) : E ≃ₐ[F] E :=
  AlgEquiv.ofCommutes ((e.symm.trans σ.toRingEquiv).trans e) (by
    intro x
    change e (σ (e.symm (algebraMap F E x))) = _
    rw [inverse_over u e he, σ.commutes, he, u.apply_symm_apply])

/-- Conjugating by a lift of a field automorphism permutes the absolute
automorphisms over the original field, preserving their multiplication. -/
theorem conjugate_galois (u : F ≃+* F) (e : E ≃+* E)
    (he : ∀ x : F, e (algebraMap F E x) = algebraMap F E (u x)) :
    ∃ ψ : (E ≃ₐ[F] E) ≃* (E ≃ₐ[F] E), ∀ σ x, ψ σ (e x) = e (σ x) := by
  let f := conjugateAut u e he
  let g := conjugateAut u.symm e.symm (inverse_over u e he)
  have hf (σ : E ≃ₐ[F] E) (x : E) : f σ x = e (σ (e.symm x)) := rfl
  have hg (σ : E ≃ₐ[F] E) (x : E) : g σ x = e.symm (σ (e x)) := rfl
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, map_mul' := ?_ }, ?_⟩
  · intro σ
    exact AlgEquiv.ext fun x => by rw [hg, hf, e.symm_apply_apply, e.symm_apply_apply]
  · intro σ
    exact AlgEquiv.ext fun x => by rw [hf, hg, e.apply_symm_apply, e.apply_symm_apply]
  · intro σ τ
    exact AlgEquiv.ext fun x => by rw [hf, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      hf, hf, e.symm_apply_apply]
  · intro σ x
    change f σ (e x) = _
    rw [hf, e.symm_apply_apply]

end Conjugation

/-- Lift the specific automorphism of the polynomial ring, remembering
both its restriction on coordinates and its action on Galois elements. -/
theorem lift_coordinates {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    (F E : Type*) [Field F] [Field E] [Algebra K E] [Algebra A F]
    [IsFractionRing A F] [Algebra F E] [IsAlgClosure F E] [Algebra A E]
    [IsScalarTower K A E] [IsScalarTower A F E] (b : A ≃ₐ[K] A) :
    ∃ (e : E ≃ₐ[K] E) (ψ : (E ≃ₐ[F] E) ≃* (E ≃ₐ[F] E)),
      (∀ p : A, e (algebraMap A E p) = algebraMap A E (b p)) ∧
      ∀ σ x, ψ σ (e x) = e (σ x) := by
  let u : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv b.toRingEquiv
  let f := IsAlgClosure.equivOfEquiv E E u
  have hf (x : F) : f (algebraMap F E x) = algebraMap F E (u x) :=
    IsAlgClosure.equivOfEquiv_algebraMap E E u x
  have ha (p : A) : f (algebraMap A E p) = algebraMap A E (b p) := by
    rw [IsScalarTower.algebraMap_apply A F E, hf, IsScalarTower.algebraMap_apply A F E,
      show u (algebraMap A F p) = algebraMap A F (b p) from
        IsFractionRing.ringEquivOfRingEquiv_algebraMap b.toRingEquiv p]
  have hk (c : K) : f (algebraMap K E c) = algebraMap K E c := by
    rw [IsScalarTower.algebraMap_apply K A E, ha, b.commutes]
  obtain ⟨ψ, hψ⟩ := conjugate_galois u f hf
  exact ⟨AlgEquiv.ofCommutes f hk, ψ, ha, hψ⟩

end ThreePlane.Duality
