module

public import ThreeGlobal.BranchLabelTest

/-!
# A component collision preserves the marked differential

Use either the horizontal merge or its reverse independently on each
side. The four tests need separate genericity for each diagonal pair.
The two full parameter tuples can have arbitrary positive excess.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile


open MvPolynomial ThreePlane.Cover PacketChart Branch Residual

namespace Block.Chart

variable {K L R ι : Type} [Field K] [Field L] [Algebra K L] [CommRing R]
    {n : ℕ} {d : ArmVertex ι n → ℕ} {r : VectorZ ι n}
    (g : Chart K d r)


open Obstruction

variable [Fintype ι] {d' : ArmVertex ι n → ℕ} {r' : VectorZ ι n}
    (h : Chart K d' r') [Algebra K R] [IsDomain R] [Infinite L]
    {j ρ : R →ₐ[K] L} {x y : g.Slot ⊕ h.Slot → R}

theorem diagonal_pairs
    (c : Collision (product g.polynomials h.polynomials) j ρ x y) (i k : Bool) :
    AlgebraicIndependent K (g.two h (ρ ∘ x) i k) := by
  rw [two_eq]
  exact c.projection ((g.supported j ρ i).prod (h.supported j ρ k))

/-- For any two graph incidences, if a relative algebraic label ramifies
in the sense of a collision at a height-one chart point, the ambient
representations remain perpendicular under the four zero pairings. -/
theorem collision_perp [IsAlgClosed L]
    (e : g.Orthogonal h) (c : Collision (product g.polynomials h.polynomials) j ρ x y)
    (p : Perp (g.outer (j ∘ x ∘ Sum.inl)) (h.outer (j ∘ x ∘ Sum.inr))) :
    Perp (g.outer (ρ ∘ x ∘ Sum.inl)) (h.outer (ρ ∘ x ∘ Sum.inr)) := by
  rw [g.test h _ _ e] at p ⊢
  intro i k
  exact (p i k).joint (g.two_generic h c.gen i k) (g.diagonal_pairs h c i k)

end Block.Chart

end ThreePlane.Exchange
