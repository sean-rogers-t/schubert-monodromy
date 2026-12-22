module

public import Schubert.ActualPoints
public import Schubert.Naturality

@[expose] public section

/-! # Order two for the local Grassmannian projection

The hypotheses select a generic ramification divisor in the moving
space. We work over its field K and test all lifts of the distinguished
point to augmented local K-algebras. The same local homomorphism induces
the forgetful projection on every such test algebra.
-/

noncomputable section
namespace Schubert.Descent
open Jet FrameMap GrassIncidence Augmented Module

universe u

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K]
  [Fintype α] [Fintype β] [Fintype ι] {γ : ι → Type*} {a : ι → ℕ}
  [∀ i, Fintype (γ i)] (s : Splittings K α β (fun i => Fintype.card β - a i) γ)
  (z : SFrame K α β a) [DecidableEq (TgtIdx α β a)]

section Points
variable {R : Type*} [CommRing R] [Algebra K R] (ρ : R →ₐ[K] K)
  (n : Normalized s (forget z)) (op : OpenTail z.1.1 (forget z))
  (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)

/-- Based maps from the target local ring are exactly lifts of the input subspaces. -/
def inputs (n : Normalized s (forget z)) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) :
    TestPoint (targetI_le s z) ρ ≃ InputLifts z ρ γ :=
  (targetPoints s z ρ n hρ).trans (Equiv.ofBijective _ (toInputs_bijective s z ρ n hρ))

/-- Based maps from the source local ring are exactly unmarked incidence lifts. -/
def incidence (n : Normalized s (forget z)) (op : OpenTail z.1.1 (forget z))
    (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) :
    TestPoint (sourceI_le s z) ρ ≃ IncidenceLifts z ρ γ :=
  (sourcePoints s z ρ n op hρ).trans
    (Equiv.ofBijective _ (toIncidence_bijective s z ρ n op hρ))

include n op hρ

/-- Forgetting the solution is precomposition with the local pullback.
This statement is quantified over arbitrary lifts of actual subspaces. -/
theorem forgetPlane_pullback (p : IncidenceLifts z ρ γ) :
    ((inputs s z ρ n hρ).symm (forgetPlane z ρ p)).val =
      ((incidence s z ρ n op hρ).symm p).val.comp (pullback s z) := by
  obtain ⟨q,rfl⟩ := (incidence s z ρ n op hρ).surjective p
  rw [Equiv.symm_apply_apply]
  let t := (targetPoints s z ρ n hρ).symm (projection s z ρ (sourcePoints s z ρ n op hρ q))
  have eq : (inputs s z ρ n hρ).symm
      (forgetPlane z ρ (incidence s z ρ n op hρ q)) = t := by
    apply (inputs s z ρ n hρ).injective
    rw [Equiv.apply_symm_apply]
    exact congrArg (toInputs s z ρ) ((targetPoints s z ρ n hρ).apply_symm_apply _).symm
  rw [eq]
  exact projection_pullback s z ρ n op hρ q

end Points

variable [DecidableEq α] [DecidableEq β] [DecidableEq ι] [CharZero K]
  {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

/-- Local descent at a surviving generic divisor. The parameters of
Ramification live in the two indicated local rings. The last clause
identifies their homomorphism on every local test algebra over K.
Existence of a surviving divisor and global gluing are separate questions. -/
theorem ramification_descent (h : Survives k e z) :
    ∃ (s : Splittings K α β (fun i => Fintype.card β - a i)
        (Co K α β (fun i => Fintype.card β - a i)))
      (n : Normalized s (forget z)) (op : OpenTail z.1.1 (forget z)),
      Ramification s z ∧
      ∀ (R : Type u) [CommRing R] [Algebra K R] (ρ : R →ₐ[K] K)
        (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
        (p : IncidenceLifts z ρ (Co K α β (fun i => Fintype.card β - a i))),
        ((inputs s z ρ n hρ).symm (forgetPlane z ρ p)).val =
          ((incidence s z ρ n op hρ).symm p).val.comp (pullback s z) := by
  obtain ⟨s,n,op,index⟩ := exists_ramified_chart h
  exact ⟨s,n,op,index,fun _ _ _ ρ hρ p => forgetPlane_pullback s z ρ n op hρ p⟩

end Schubert.Descent
