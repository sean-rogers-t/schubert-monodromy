module

public import Schubert.MovingPrime
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Dominance of the map on moving frames

A single injective differential in the square chart makes the augmented
determinant a nonzero polynomial. The adjugate lifts every target partial
derivative after scaling by that determinant. Thus the kernel of substitution
is closed under partial derivatives. In characteristic zero this prevents
a nonzero polynomial relation on the generic target.
-/

noncomputable section
namespace Schubert.FrameMap
open Matrix MvPolynomial Derivative Augmented

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

/-- The evaluated augmented determinant detects injectivity on *all* coordinates. -/
theorem jacobian_ne_iff [DecidableEq ι] [DecidableEq β]
    (e : (ι × β) ≃ Out α β ι a) (z : SFrame K α β a) :
    aeval (entries z) (jacobian k (Extra α β a) e) ≠ 0 ↔
      Function.Injective (differential z) := by
  rw [as_coords, aeval_jacobian, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hinj x y h
    obtain ⟨u,rfl⟩ := (sourceChange e z).symm.surjective x
    obtain ⟨v,rfl⟩ := (sourceChange e z).symm.surjective y
    have h' := congrArg (targetChange z) h
    rw [differential_apply, differential_apply, differential_field e z _ (coeffs z),
      differential_field e z _ (coeffs z)] at h'
    rw [Prod.mk.injEq] at h'
    exact congrArg (sourceChange e z).symm (Prod.ext (hinj h'.1) h'.2)
  · intro hinj x y h
    have same : (x, 0) = ((y, 0) : Common K α β a) := by
      apply (sourceChange e z).symm.injective
      apply hinj
      apply (targetChange z).injective
      rw [differential_apply, differential_apply, differential_field e z _ (coeffs z),
        differential_field e z _ (coeffs z)]
      exact Prod.ext h rfl
    exact congrArg Prod.fst same

/-- Any transverse point suffices, with no genericity condition on that point. -/
theorem jacobian_nonzero [DecidableEq ι] [DecidableEq β]
    (e : (ι × β) ≃ Out α β ι a) (z : SFrame k α β a)
    (hz : Function.Injective (differential z)) :
    jacobian k (Extra α β a) e ≠ 0 := by
  intro zero
  exact (jacobian_ne_iff (k := k) e z).mpr hz (by rw [zero, map_zero])

/-- Over characteristic zero the target coordinates at a generic framed
source are algebraically independent. -/
theorem generic_values [CharZero K]
    (e : (ι × β) ≃ Out α β ι a) (z : SFrame k α β a)
    (hz : Function.Injective (differential z)) (w : SFrame K α β a)
    (hw : AlgebraicIndependent k (entries w)) :
    AlgebraicIndependent k (values w) := by
  classical
  by_contra dep
  obtain ⟨b,hb,j,hj⟩ := target_equation (values w) dep
  rw [← eval_pullback] at hb hj
  have zero := hw.eq_zero_of_aeval_eq_zero _ hb
  obtain ⟨D,hD⟩ := scaled_polynomial (k := k) e j
  have h := Branch.scaled_target _ _ j D hD b
  rw [zero, map_zero] at h
  exact hj (by rw [(mul_eq_zero.mp h.symm).resolve_left (jacobian_nonzero e z hz), map_zero])

omit [Fintype α] [Fintype ι] in
/-- The flattened source of any tuple has exactly those entries. -/
theorem entries_unflatten (x : SrcIdx α β a → K) :
    entries ((sEquiv (a := a)).symm x) = x := by
  funext j
  rcases j with ((⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) | (⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩)) <;> rfl

/-- The coordinate entries of the generic source in its rational function field. -/
def generic_source (k α β : Type*) [Field k] [Fintype β] {ι : Type*} (a : ι → ℕ) :
    SFrame (FractionRing (MvPolynomial (SrcIdx α β a) k)) α β a :=
  (sEquiv (a := a)).symm fun i => algebraMap (MvPolynomial (SrcIdx α β a) k) (FractionRing (MvPolynomial (SrcIdx α β a) k)) (X i)

omit [Fintype α] [Fintype ι] in
theorem generic_source_independent :
    AlgebraicIndependent k (entries (generic_source k α β a)) := by
  rw [generic_source, entries_unflatten]
  let A := MvPolynomial (SrcIdx α β a) k
  let E := IsScalarTower.toAlgHom k A (FractionRing A)
  have eq : aeval (fun i => algebraMap A (FractionRing A) (X i)) = E :=
    (aeval_unique E).symm
  rw [algebraicIndependent_iff_injective_aeval, eq]
  exact IsFractionRing.injective A (FractionRing A)

/-- Injection of polynomial rings in the direction opposite to the map of frames. -/
theorem pullback_injective [CharZero k]
    (e : (ι × β) ≃ Out α β ι a) (z : SFrame k α β a)
    (hz : Function.Injective (differential z)) :
    Function.Injective (aeval (polynomials k α β a) :
      MvPolynomial (TgtIdx α β a) k →ₐ[k] MvPolynomial (SrcIdx α β a) k) := by
  let w := generic_source k α β a
  have hi := generic_values e z hz w generic_source_independent
  intro b c h
  apply (algebraicIndependent_iff_injective_aeval.mp hi)
  rw [← eval_pullback, ← eval_pullback, h]

end Schubert.FrameMap
