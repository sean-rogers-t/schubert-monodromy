module

public import ThreeCover.OneDouble

/-!
# The point count on a closed subscheme retaining the obstructed tangent

Precomposition transports the first and second product identities.
For a quotient algebra this detects equality of points and coefficients,
so a surviving tangent inherits the obstruction and uniqueness.
-/

@[expose] public section

namespace ThreePlane.Cover

open Module LocalLength

variable {L A B : Type*} [Field L] [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
  {π : B →ₐ[L] L} {d e : B →ₗ[L] L}

/-- Precomposition preserves the first-order coefficient identity. -/
theorem first_pullback (φ : A →ₐ[L] B) (hd : First π d) :
    First (π.comp φ) (d.comp φ.toLinearMap) := by
  intro x y
  change d (φ (x * y)) = π (φ x) * d (φ y) + d (φ x) * π (φ y)
  rw [map_mul, hd]

/-- Precomposition preserves both coefficients of a second-order lift. -/
theorem second_pullback (φ : A →ₐ[L] B) (he : Second π d e) :
    Second (π.comp φ) (d.comp φ.toLinearMap) (e.comp φ.toLinearMap) := by
  intro x y
  change e (φ (x * y)) = π (φ x) * e (φ y) + d (φ x) * d (φ y) + e (φ x) * π (φ y)
  rw [map_mul, he]

/-- A tangent spanning the directions upstairs still spans on the quotient. -/
theorem spans_of_pullback (φ : A →ₐ[L] B) (hφ : Function.Surjective φ)
    (hs : Spans (π.comp φ) (d.comp φ.toLinearMap)) : Spans π d := by
  intro f hf
  obtain ⟨a, ha⟩ := hs _ (first_pullback φ hf)
  refine ⟨a, LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hφ y
  exact LinearMap.congr_fun ha x

/-- A lift in the quotient would pull back to a lift in the original algebra. -/
theorem no_second_of_pullback (φ : A →ₐ[L] B)
    (hno : ¬ ∃ e : A →ₗ[L] L, Second (π.comp φ) (d.comp φ.toLinearMap) e) :
    ¬ ∃ e : B →ₗ[L] L, Second π d e := by
  rintro ⟨e, he⟩
  exact hno ⟨_, second_pullback φ he⟩

/-- A quotient cannot create tangent directions away from the marked point. -/
theorem no_first_elsewhere_of_pullback (φ : A →ₐ[L] B) (hφ : Function.Surjective φ)
    (h : ∀ Λ : A →ₐ[L] L, Λ ≠ π.comp φ → ∀ f : A →ₗ[L] L, First Λ f → f = 0) :
    ∀ τ : B →ₐ[L] L, τ ≠ π → ∀ f : B →ₗ[L] L, First τ f → f = 0 := by
  intro τ hτ f hf
  have hne : τ.comp φ ≠ π.comp φ := by
    intro he
    apply hτ
    apply AlgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hφ y
    exact DFunLike.congr_fun he x
  have hz := h _ hne _ (first_pullback φ hf)
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hφ y
  exact LinearMap.congr_fun hz x

/-- A closed subscheme retaining the nonzero tangent has exactly one fewer
point than the dimension of its coordinate algebra. Only the quotient
needs to be of finite type. -/
theorem closed_card_add_one_eq_finrank [IsAlgClosed L] [Algebra.FiniteType L B]
    (φ : A →ₐ[L] B) (hφ : Function.Surjective φ)
    (hd : First π d) (hne : d ≠ 0)
    (hs : Spans (π.comp φ) (d.comp φ.toLinearMap))
    (hno : ¬ ∃ e : A →ₗ[L] L, Second (π.comp φ) (d.comp φ.toLinearMap) e)
    (h : ∀ Λ : A →ₐ[L] L, Λ ≠ π.comp φ → ∀ f : A →ₗ[L] L, First Λ f → f = 0) :
    Nat.card (B →ₐ[L] L) + 1 = finrank L B :=
  oneDouble_card_add_one_eq_finrank hd hne (spans_of_pullback φ hφ hs)
    (no_second_of_pullback φ hno) (no_first_elsewhere_of_pullback φ hφ h)

end ThreePlane.Cover
