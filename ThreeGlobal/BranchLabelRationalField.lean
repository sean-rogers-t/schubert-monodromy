module

public import ThreeGlobal.BranchLabelRationalHorizontal

/-!
# A proper horizontal extension contains a new algebraic constant

The base consists of a coefficient field and independent parameters.
If an intermediate field above the base is pointwise fixed by every
automorphism fixing those parameters and all algebraic constants, then
any strict enlargement of the base contains a new algebraic constant.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Residual

open Branch

variable {E L J : Type} [Field E] [Field L] [Algebra E L] [CharZero E] [IsAlgClosed L]
    {u : J → L} {D : IntermediateField E L}

/-- The coefficient belongs to D itself because each D-automorphism fixes
it. No normality or algebraicity of D over the rational base is required. -/
theorem proper_horizontal (hi : AlgebraicIndependent E u)
    (le : coordField E u ≤ D) (proper : D ≠ coordField E u)
    (fix : ∀ σ : L ≃ₐ[E] L, (∀ j, σ (u j) = u j) →
      (∀ z : L, IsAlgebraic E z → σ z = z) → ∀ z ∈ D, σ z = z) :
    ∃ z ∈ D, IsAlgebraic E z ∧ z ∉ Set.range (algebraMap E L) := by
  have ex : ∃ w ∈ D, w ∉ coordField E u := by
    by_contra! h
    exact proper (le_antisymm (fun _ hw => h _ hw) le)
  obtain ⟨w,hw,ne⟩ := ex
  have moves : ∃ τ : L ≃ₐ[E] L, (∀ j, τ (u j) = u j) ∧ τ w ≠ w := by
    by_contra! h
    exact ne (mem_coord_of_fixed h)
  obtain ⟨τ,hτ,m⟩ := moves
  obtain ⟨z,ha,nz,hz⟩ := moved_coefficient hi (fun σ h e => fix σ h e w hw) hτ m
  refine ⟨z,?_,ha,?_⟩
  · obtain ⟨c,hc⟩ := scalar_of_fixed (K := D) (z := z) (fun σ =>
      hz (σ.restrictScalars E)
        (fun j => σ.commutes (⟨u j,le (IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩)⟩ : D))
        (σ.commutes (⟨w,hw⟩ : D)))
    exact hc ▸ c.property
  rintro ⟨e,rfl⟩
  exact nz (τ.commutes e)

end ThreePlane.Exchange.Residual
