module

public import ThreePlane.Tangent

/-!
Pass from solvability for all independent full-flag positions to
solvability for one selected step per input. Inactive steps are padded
by the whole space. This avoids discarding constraints in a relation.
-/

@[expose] public section
noncomputable section

namespace ThreePlane

open Module

variable {F V ι J : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Every translate has a solution satisfying the stated rank bounds. -/
def AllFlags (U : ι → J → Submodule F V) (r : ι → J → ℕ) (k : ℕ) : Prop :=
  ∀ g : ι → V ≃ₗ[F] V, ∃ H' : Submodule F V, finrank F H' = k ∧
    ∀ i j, r i j ≤ finrank F ↥(H' ⊓ (U i j).map (g i).toLinearMap)

variable [FiniteDimensional F V]

theorem move_subspace {S R : Submodule F V} (heq : finrank F R = finrank F S) :
    ∃ g : V ≃ₗ[F] V, S.map g.toLinearMap = R := by
  let f : S ≃ₗ[F] R := LinearEquiv.ofFinrankEq _ _ heq.symm
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
    change g v ∈ R
    exact (hg ⟨v,hv⟩) ▸ (f ⟨v,hv⟩).property
  · intro x hx
    obtain ⟨v, hv⟩ := f.surjective ⟨x,hx⟩
    exact Submodule.mem_map.mpr ⟨v, v.property, (hg v).symm.trans (congrArg Subtype.val hv)⟩

variable {H : Submodule F V} {P : ι → Submodule F V} {U : ι → J → Submodule F V}
  {r : ι → J → ℕ} {k : ℕ}

theorem AllFlags.selected (h : AllFlags U r k) (hk : finrank F H = k)
    (hr : ∀ i j, finrank F ↥(H ⊓ U i j) = r i j)
    (sel : ∀ i, P i = ⊤ ∨ ∃ j, P i = U i j) : DominatesSteps H P := by
  intro R he
  choose g hg using fun i => move_subspace (S := P i) (he i)
  obtain ⟨H', hh, hmeet⟩ := h g
  refine ⟨H', hh.trans hk.symm, fun i => ?_⟩
  rw [← hg i]
  rcases sel i with hit | ⟨j, hij⟩
  · rw [hit, Submodule.map_top, LinearMap.range_eq_top.mpr (g i).surjective,
      inf_top_eq, inf_top_eq, hh, hk]
  rw [hij, hr i j]
  exact hmeet i j

end ThreePlane
