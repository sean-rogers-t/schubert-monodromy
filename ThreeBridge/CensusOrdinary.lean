module

public import ThreeCover.OneDouble

/-!
# The geometric fiber when every tangent vanishes

The first neighborhoods are scalar factors and exhaust the algebra.
The empty product is allowed, so the argument requires no chosen point.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Cover

open Module LocalLength

variable {L B : Type*} [Field L] [CommRing B] [Algebra L B] [Algebra.FiniteType L B]

theorem finite_points_of_no_first
    (h : ∀ π : B →ₐ[L] L, ∀ f, First π f → f = 0) : Finite (B →ₐ[L] L) :=
  Set.finite_univ_iff.mp (finite_no_first.subset fun π _ => h π)

variable [IsAlgClosed L]

/-- The components are indexed by all rational points of the original algebra. -/
def ordinaryEquiv (h : ∀ π : B →ₐ[L] L, ∀ f, First π f → f = 0) :
    B ≃ₐ[L] ((B →ₐ[L] L) → L) := by
  have := finite_points_of_no_first h
  refine (AlgEquiv.ofBijective (neighborhoodMap L B)
    ⟨neighborhoodMap_injective ?_, neighborhoodMap_surjective⟩).trans
    (AlgEquiv.piCongrRight fun π => ordinaryNeighborhood (h π))
  intro π
  obtain ⟨s, hs, hk⟩ := exists_annihilator_of_no_first (augIdeal_fg π) (h π)
  exact ⟨s, hs, fun x hx => hk x (Ideal.pow_le_self (by decide : 2 ≠ 0) hx)⟩

theorem ordinary_card_eq_finrank (h : ∀ π : B →ₐ[L] L, ∀ f, First π f → f = 0) :
    Nat.card (B →ₐ[L] L) = finrank L B := by
  have := finite_points_of_no_first h
  let := Fintype.ofFinite (B →ₐ[L] L)
  rw [Nat.card_eq_fintype_card, (ordinaryEquiv h).toLinearEquiv.finrank_eq, finrank_pi]

end ThreePlane.Cover
