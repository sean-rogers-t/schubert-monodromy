module

public import Schubert.PenSimpleGeneric
public import Schubert.DenseFrame
public import Schubert.PenAvoid

@[expose] public section

/-!
# Polynomial conditions for a tangency at a critical point

Record the pencil equation, a lift of the direction and the vanishing
of the augmented Jacobian together. The equations make sense over any
algebra of the coefficient field and commute with substitution.
-/

noncomputable section
namespace Schubert.PenSimple
open MvPolynomial FrameMap Augmented

universe u
variable (k : Type u) [Field k] {α β ι J : Type u}
  [Fintype α] [Fintype β] [Fintype ι] [DecidableEq β] [DecidableEq ι] {a : ι → ℕ}
  (sq : (ι × β) ≃ Out α β ι a) (σ : TgtIdx α β a ≃ J)
  (e : J → Prop) [DecidablePred e]

def tests {A : Type u} [CommRing A] [Algebra k A] (x v : J → A) (t : A)
    (r s : SrcIdx α β a → A) : Option (TgtIdx α β a ⊕ TgtIdx α β a) → A
  | none => aeval r (jacobian k (Extra α β a) sq)
  | some (.inl j) => tEquiv (a := a) (forget ((sEquiv (a := a)).symm r)) j -
      PenAvoid.affine e x v t (σ j)
  | some (.inr j) => tEquiv (a := a) (differential ((sEquiv (a := a)).symm r)
      ((sEquiv (a := a)).symm s)) j - (if e (σ j) then v (σ j) else 0)

theorem map_tests {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (x v : J → A) (t : A) (r s : SrcIdx α β a → A) :
    φ ∘ tests k sq σ e x v t r s =
      tests k sq σ e (φ ∘ x) (φ ∘ v) (φ t) (φ ∘ r) (φ ∘ s) := by
  funext i
  rcases i with _ | (j | j)
  · exact comp_aeval_apply r φ _
  · rw [Function.comp_apply, tests, tests, map_sub]
    refine congrArg₂ (· - ·) (congrFun (map_polynomial (a := a) φ.toRingHom r) j) ?_
    by_cases hj : e (σ j) <;> simp [PenAvoid.affine, hj]
  · rw [Function.comp_apply, tests, tests, map_sub]
    refine congrArg₂ (· - ·) (congrFun (map_polynomial_diff (a := a) φ.toRingHom r s) j) ?_
    by_cases hj : e (σ j) <;> simp [hj]

variable {K : Type u} [Field K] [Algebra k K]

theorem tests_zero (x v : J → K) (t : K) (z w : SFrame K α β a) :
    tests k sq σ e x v t (sEquiv (a := a) z) (sEquiv (a := a) w) = 0 ↔
      ¬ Function.Injective (differential z) ∧
      values z = PenAvoid.affine e x v t ∘ σ ∧
      tEquiv (a := a) (differential z w) =
        (fun j => if e (σ j) then v (σ j) else 0) := by
  have h : aeval (sEquiv (a := a) z) (jacobian k (Extra α β a) sq) = 0 ↔
      ¬ Function.Injective (differential z) := by
    rw [← jacobian_ne_iff (k := k) sq z, Ne, not_not]
    rfl
  constructor
  · intro H
    refine ⟨h.mp (congrFun H none), funext fun j => ?_, funext fun j => ?_⟩
    · have eq := congrFun H (some (.inl j))
      rw [tests, Pi.zero_apply, sub_eq_zero, LinearEquiv.symm_apply_apply] at eq
      exact eq
    · have eq := congrFun H (some (.inr j))
      rw [tests, Pi.zero_apply, sub_eq_zero, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply] at eq
      exact eq
  · rintro ⟨h₁, h₂, h₃⟩
    funext i
    rcases i with _ | (j | j)
    · exact h.mpr h₁
    · rw [tests, Pi.zero_apply, sub_eq_zero, LinearEquiv.symm_apply_apply]
      exact congrFun h₂ j
    · rw [tests, Pi.zero_apply, sub_eq_zero, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply]
      exact congrFun h₃ j

theorem tests_nonzero [CharZero K] (x v : J → K) (t : K) (r s : SrcIdx α β a → K)
    (h : AlgebraicIndependent k (Sum.elim x v)) : tests k sq σ e x v t r s ≠ 0 := by
  obtain ⟨z, rfl⟩ := (sEquiv (a := a)).surjective r
  obtain ⟨w, rfl⟩ := (sEquiv (a := a)).surjective s
  intro zero
  obtain ⟨bad, hz, hw⟩ := (tests_zero k sq σ e x v t z w).mp zero
  have dim := (sourceChange sq z).finrank_eq.trans (targetChange z).finrank_eq.symm
  exact bad ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr
    (generic σ e h t z w hz hw))

end Schubert.PenSimple

