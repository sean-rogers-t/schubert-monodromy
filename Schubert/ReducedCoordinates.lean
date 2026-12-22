module

public import Schubert.SourceFamily
public import Schubert.QuotientPointsLinear

@[expose] public section

/-! # Lifting coordinate systems from residue fields

A specialization to the residue field allows actual vector lifts inside
each of the given submodules. A lifted basis spans by the unit-minor
test and the fact that containment in equal quotient rank is equality.
No coefficient field inside the local ring is needed.
-/

noncomputable section
namespace Schubert.Parametric
open Module Global Descent

variable {R K α β J : Type*} [CommRing R] [Field K] [Fintype α] [Fintype β]
  {n : ℕ} (ρ : R →+* K)

/-- For a surjective ring map, the coordinate image already spans itself. -/
theorem lift_vector (sur : Function.Surjective ρ) (P : Plane R α β n)
    (y : Space K α β) (hy : y ∈ (mapPlane ρ P).toSubmodule) :
    ∃ x ∈ P.toSubmodule, mapAmbient ρ x = y := by
  let M := mapAmbient (α:=α) (β:=β) ρ '' (P.toSubmodule : Set _)
  change y ∈ Submodule.span K M at hy
  change y ∈ M
  refine Submodule.span_induction (p := fun z _ => z ∈ M) (fun _ h => h) ?_ ?_ ?_ hy
  · exact ⟨0,P.toSubmodule.zero_mem,
      Prod.ext (funext fun _ => map_zero ρ) (funext fun _ => map_zero ρ)⟩
  · rintro _ _ _ _ ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩
    exact ⟨x+z,P.toSubmodule.add_mem hx hz,
      Prod.ext (funext fun _ => map_add ρ _ _) (funext fun _ => map_add ρ _ _)⟩
  · rintro c _ _ ⟨x,hx,rfl⟩
    obtain ⟨r,rfl⟩ := sur c
    exact ⟨r • x,P.toSubmodule.smul_mem _ hx,
      Prod.ext (funext fun _ => map_mul ρ _ _) (funext fun _ => map_mul ρ _ _)⟩

variable [Fintype J]

/-- A family inside P spanning its specialization with exactly the
right number of columns necessarily spans P itself. -/
theorem span_of_full_rank (hu : ∀ r, ρ r ≠ 0 → IsUnit r)
    (P : Plane R α β n) (v : J → Space R α β) (mem : ∀ i, v i ∈ P.toSubmodule)
    (hs : (mapPlane ρ P).toSubmodule =
      Submodule.span K (Set.range (mapAmbient ρ ∘ v)))
    (rank : finrank K (mapPlane ρ P).toSubmodule = Fintype.card J) :
    P.toSubmodule = Submodule.span R (Set.range v) := by
  have corank : Fintype.card α + Fintype.card β - Fintype.card J = n := by
    have h := GrassField.dimension (mapPlane ρ P)
    rw [finrank_prod,finrank_pi,finrank_pi,rank] at h
    omega
  obtain ⟨Q,hQ⟩ := columns_plane ρ hu v (hs ▸ rank) corank
  have eq : Q = P := by
    apply Atlas.grass_eq_of_le
    rw [hQ]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem i
  exact eq ▸ hQ

theorem lift_spanning_columns (sur : Function.Surjective ρ) (hu : ∀ r, ρ r ≠ 0 → IsUnit r)
    (P : Plane R α β n) (v : J → Space K α β)
    (hs : (mapPlane ρ P).toSubmodule = Submodule.span K (Set.range v))
    (rank : finrank K (mapPlane ρ P).toSubmodule = Fintype.card J) :
    ∃ w : J → Space R α β, mapAmbient ρ ∘ w = v ∧
      P.toSubmodule = Submodule.span R (Set.range w) := by
  choose w mem red using fun i => lift_vector ρ sur P (v i)
    (by rw [hs]; exact Submodule.subset_span ⟨i,rfl⟩)
  have h : mapAmbient ρ ∘ w = v := funext red
  exact ⟨w,h,span_of_full_rank ρ hu P w mem (by rw [h,hs]) rank⟩

end Schubert.Parametric
