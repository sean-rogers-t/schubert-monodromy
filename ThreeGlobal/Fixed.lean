module

public import ThreeGlobal.Symmetry
public import Mathlib.FieldTheory.Galois.GaloisClosure

@[expose] public section
noncomputable section
namespace ThreePlane.Place

/-- If the only elements fixed by every divisorial inertia element lie in
the base field, products of these automorphisms interpolate every finite
set. Restrict to a finite Galois extension containing the chosen set. -/
theorem fixed_dense (R F E : Type) [CommRing R] [Field F] [Field E]
    [Algebra R E] [Algebra F E] [CharZero F] [IsAlgClosure F E]
    (h : ∀ x : E, (∀ σ ∈ divisorialInertia R F E, σ x = x) →
      ∃ c : F, algebraMap F E c = x) : DenseInertia R F E := by
  intro s hs σ
  have : Finite s := hs
  let M := FiniteGaloisIntermediateField.adjoin F s
  let H := Subgroup.closure (divisorialInertia R F E)
  let ρ : (E ≃ₐ[F] E) →* (M ≃ₐ[F] M) := AlgEquiv.restrictNormalHom M
  have res (τ : E ≃ₐ[F] E) (y : M) : (ρ τ y : E) = τ y :=
    AlgEquiv.restrictNormalHom_apply M.toIntermediateField τ y
  have fixed : IntermediateField.fixedField (H.map ρ) = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    rw [IntermediateField.mem_fixedField_iff] at hy
    obtain ⟨c, hc⟩ := h y (by
      intro τ hτ
      rw [← res, hy (ρ τ) ⟨τ, Subgroup.subset_closure hτ, rfl⟩])
    exact IntermediateField.mem_bot.mpr ⟨c, Subtype.ext hc⟩
  have full : H.map ρ = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField (H.map ρ),
      fixed, IntermediateField.fixingSubgroup_bot]
  have mem : ρ σ ∈ H.map ρ := by rw [full]; exact Subgroup.mem_top _
  obtain ⟨τ, hτ, he⟩ := mem
  refine ⟨τ, hτ, fun z hz => ?_⟩
  let y : M := ⟨z, FiniteGaloisIntermediateField.subset_adjoin F s hz⟩
  change τ y = σ y
  rw [← res, ← res σ, he]

end ThreePlane.Place
