module

public import Schubert.GlobalProjection
public import Schubert.FiberCriterion
public import Schubert.LocalIntersection
public import Schubert.LocalLine

@[expose] public section

/-! # Forgetting line marks over a local test algebra

The augmentation is surjective, so the coordinate image of any plane is
already a subspace. If the two special fibers intersect in a line, there
is at most one Grassmannian line in the intersection upstairs. Its
existence is equivalent to the unmarked condition on this test ring.
-/

noncomputable section
namespace Schubert.Global
open Descent Module GrassIncidence

variable {K R α β : Type*} [Field K] [CommRing R] [Algebra K R]
    [Fintype α] [Fintype β] (ρ : R →ₐ[K] K) {m n : ℕ}

/-- Base change along the augmentation takes exactly the coordinate image. -/
theorem mapPlane_reduce (N : Plane R α β n) :
    Reduces ρ N.toSubmodule (mapPlane ρ.toRingHom N).toSubmodule := by
  let F := mapAmbient (α:=α) (β:=β) ρ.toRingHom
  let U := F '' (N.toSubmodule : Set _)
  change U = (Submodule.span K U : Set _)
  apply Set.Subset.antisymm Submodule.subset_span
  intro x hx
  refine Submodule.span_induction (p := fun y _ => y ∈ U) (fun _ h => h) ?_ ?_ ?_ hx
  · exact ⟨0,N.toSubmodule.zero_mem,
      Prod.ext (funext fun _ => map_zero ρ) (funext fun _ => map_zero ρ)⟩
  · rintro _ _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,N.toSubmodule.add_mem ha hb,
      Prod.ext (funext fun _ => map_add ρ _ _) (funext fun _ => map_add ρ _ _)⟩
  · rintro c _ _ ⟨a,ha,rfl⟩
    refine ⟨algebraMap K R c • a,N.toSubmodule.smul_mem _ ha,?_⟩
    apply Prod.ext <;> funext i <;> simp [F,mapAmbient,smul_eq_mul]

theorem mapPlane_eq_iff (N : Plane R α β n) (M : Plane K α β n) :
    mapPlane ρ.toRingHom N = M ↔ Reduces ρ N.toSubmodule M.toSubmodule := by
  constructor
  · rintro rfl
    exact mapPlane_reduce ρ N
  · intro red
    exact Grassmannian.ext (SetLike.ext' ((mapPlane_reduce ρ N).symm.trans red))

variable (hρ : ∀ r, ρ r ≠ 0 → IsUnit r) (pos : 0 < Fintype.card α + Fintype.card β)

include hρ pos

theorem line_meets (H : Plane R α β m) (P : Plane R α β n)
    (L : Line R α β) (hL : L.toSubmodule ≤ H.toSubmodule ⊓ P.toSubmodule) :
    MeetsLine H.toSubmodule P.toSubmodule := by
  obtain ⟨x,hx,g,hg⟩ := line_generator ρ hρ pos L
  exact ⟨x,(hL hx).1,(hL hx).2,g,hg⟩

theorem line_eq_intersection (H : Plane R α β m) (P : Plane R α β n)
    (H₀ P₀ : Submodule K ((α → K) × (β → K)))
    (rh : Reduces ρ H.toSubmodule H₀) (rp : Reduces ρ P.toSubmodule P₀)
    (line : finrank K (H₀ ⊓ P₀ : Submodule K _) = 1)
    (L : Line R α β) (hL : L.toSubmodule ≤ H.toSubmodule ⊓ P.toSubmodule) :
    L.toSubmodule = H.toSubmodule ⊓ P.toSubmodule := by
  obtain ⟨x,hx,g,hg⟩ := line_generator ρ hρ pos L
  exact (line_eq_span ρ hρ pos L x hx g hg).trans
    (intersection_span ρ hρ H P H₀ P₀ rh rp line x (hL hx) g hg).symm

/-- Over a line intersection, forgetting a mark is reversible over every
augmented local test algebra, even with nilpotent elements. -/
theorem meetsLine_iff_unique (H : Plane R α β m) (P : Plane R α β n)
    (H₀ P₀ : Submodule K ((α → K) × (β → K)))
    (rh : Reduces ρ H.toSubmodule H₀) (rp : Reduces ρ P.toSubmodule P₀)
    (line : finrank K (H₀ ⊓ P₀ : Submodule K _) = 1) :
    MeetsLine H.toSubmodule P.toSubmodule ↔
      ∃! L : Line R α β, L.toSubmodule ≤ H.toSubmodule ⊓ P.toSubmodule := by
  constructor
  · rintro ⟨x,hx,px,g,hg⟩
    obtain ⟨L,hL⟩ := line_span x g hg
    have eq := hL.trans (intersection_span ρ hρ H P H₀ P₀ rh rp line x ⟨hx,px⟩ g hg).symm
    exact ⟨L,eq.le,fun M hm => Grassmannian.ext
      ((line_eq_intersection ρ hρ pos H P H₀ P₀ rh rp line M hm).trans eq.symm)⟩
  · rintro ⟨L,hL,_⟩
    exact line_meets ρ hρ pos H P L hL

end Schubert.Global
