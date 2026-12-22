module

public import Schubert.Budget

@[expose] public section

/-!
# A common hyperplane after extension of scalars

If a hyperplane in the source maps injectively, its image has codimension
at most one. After extending scalars every proper subspace containing
these vectors must be their span over the larger field.
-/

namespace Schubert.Branch
open Module LinearMap

variable {K E X Y Z : Type*} [Field K] [Field E] [Algebra K E]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [AddCommGroup Z] [Module K Z] [Module E Z] [IsScalarTower K E Z]

theorem hyperplane (f : X →ₗ[K] Y) (L : X →ₗ[K] K)
    (dim : finrank K X = finrank K Y)
    (inj : ∀ x, L x = 0 → f x = 0 → x = 0)
    (T : Y →ₗ[K] Z) (spans : Submodule.span E (Set.range T) = ⊤)
    (U V : Submodule E Z) (proper : U ≠ ⊤)
    (along : ∀ x, L x = 0 → T (f x) ∈ U ⊓ V) : U ≤ V := by
  have ex : ∃ y, T y ∉ U := by
    by_contra! h
    apply proper
    apply top_unique
    rw [← spans]
    exact Submodule.span_le.mpr (by rintro _ ⟨y,rfl⟩; exact h y)
  obtain ⟨y,hy⟩ := ex
  let A := f.comp (ker L).subtype
  let W := range A
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro x h
    exact Subtype.ext (inj x x.property h)
  have hw : finrank K W = finrank K (ker L) := finrank_range_of_inj hi
  have notin : y ∉ W := by
    rintro ⟨x,rfl⟩
    exact hy (along x x.property).1
  have lt : W < W ⊔ Submodule.span K {y} := by
    refine lt_of_le_of_ne le_sup_left (fun eq => notin ?_)
    rw [eq]
    exact (le_sup_right : Submodule.span K {y} ≤ W ⊔ _) (Submodule.subset_span rfl)
  have full : W ⊔ Submodule.span K {y} = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top]
    have h := L.finrank_range_add_finrank_ker
    have r := Submodule.finrank_le (range L)
    rw [finrank_self] at r
    have bigger : finrank K W < finrank K ↥(W ⊔ Submodule.span K {y}) :=
      lt_of_not_ge fun he => lt.ne (Submodule.eq_of_le_of_finrank_le lt.le he)
    omega
  have cover : (U ⊓ V) ⊔ Submodule.span E {T y} = ⊤ := by
    apply top_unique
    rw [← spans]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    have hz : z ∈ W ⊔ Submodule.span K {y} := by rw [full]; exact Submodule.mem_top
    obtain ⟨_,⟨x,rfl⟩,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [map_add, map_smul, ← IsScalarTower.algebraMap_smul E t (T y)]
    exact Submodule.mem_sup.mpr ⟨_,along x x.property,_,Submodule.mem_span_singleton.mpr
      ⟨algebraMap K E t,rfl⟩,rfl⟩
  intro z hz
  have hz' : z ∈ (U ⊓ V) ⊔ Submodule.span E {T y} := by rw [cover]; exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz'
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have ht : t = 0 := by
    by_contra hne
    apply hy
    have h := U.smul_mem t⁻¹ ((U.add_mem_iff_right ha.1).mp hz)
    rwa [inv_smul_smul₀ hne] at h
  rw [ht, zero_smul, add_zero]
  exact ha.2

end Schubert.Branch
