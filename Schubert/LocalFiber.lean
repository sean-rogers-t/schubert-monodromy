module

public import Schubert.GeometricFiber
public import Schubert.ForgetLocal

@[expose] public section

/-! # Forgetting the global marks over the finite locus

Fix an arbitrary family of input planes over a local test algebra. If
the marked fiber at the residue point is finite, every unmarked solution
in the family recovers unique Grassmannian lines. No chart, generator,
or finiteness condition on the lifts is required.
-/

noncomputable section
namespace Schubert.Global
open Descent GrassIncidence Module

variable {K R α β ι : Type*} [Field K] [CommRing R] [Algebra K R]
  [Fintype α] [Fintype β] {c : ι → ℕ}
  (ρ : R →ₐ[K] K) (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
  (pos : 0 < Fintype.card α + Fintype.card β) (B : Inputs R α β c)

/-- Incidence without any choices of generators or marked lines. -/
abbrev UnmarkedFiber :=
  {N : Plane R α β (Fintype.card β) //
    ∀ i, MeetsLine N.toSubmodule (B i).toSubmodule}

def omitLines (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (pos : 0 < Fintype.card α + Fintype.card β) (p : Fiber B) : UnmarkedFiber B :=
  ⟨p.1,fun i => line_meets ρ hρ pos _ _ _ (p.2 i).property⟩

theorem reduce_solution (p : UnmarkedFiber B) :
    ∀ i, Meets (mapPlane ρ.toRingHom p.val).toSubmodule
      (mapInputs ρ.toRingHom B i).toSubmodule := by
  intro i
  obtain ⟨x,hx,px,g,hg⟩ := p.property i
  refine ⟨mapAmbient ρ.toRingHom x,Submodule.subset_span ⟨x,px,rfl⟩,
    Submodule.subset_span ⟨x,hx,rfl⟩,fun hz => ?_⟩
  have zero := reduce_functional ρ x hz g
  rw [hg,map_one] at zero
  exact one_ne_zero zero

variable [Infinite K]
  (fin : Finite (Fiber (mapInputs ρ.toRingHom B)))

include hρ pos fin in
theorem unique_lines (p : UnmarkedFiber B) (i : ι) :
    ∃! L : Line R α β, L.toSubmodule ≤ p.val.toSubmodule ⊓ (B i).toSubmodule := by
  have line := ((finite_fiber_iff _ pos).mp fin).2
    ⟨_,solution_dim _,reduce_solution ρ B p⟩ i
  exact (meetsLine_iff_unique ρ hρ pos p.val (B i) _ _
    (mapPlane_reduce ρ p.val) (mapPlane_reduce ρ (B i)) line).mp (p.property i)

include fin in
theorem omitLines_bijective : Function.Bijective (omitLines ρ B hρ pos) := by
  constructor
  · intro p q he
    have hn : p.1 = q.1 := congrArg Subtype.val he
    apply (fiberEquiv B).injective
    apply Subtype.ext
    apply total_ext
    · rfl
    · exact hn
    intro i
    apply (unique_lines ρ hρ pos B fin (omitLines ρ B hρ pos p) i).unique (p.2 i).property
    change (q.2 i).val.toSubmodule ≤ p.1.toSubmodule ⊓ (B i).toSubmodule
    rw [hn]
    exact (q.2 i).property
  · intro p
    choose L hL using fun i => (unique_lines ρ hρ pos B fin p i).exists
    exact ⟨⟨p.val,fun i => ⟨L i,hL i⟩⟩,rfl⟩

/-- The comparison holds on local families with nilpotents. -/
def localForget (hρ : ∀ r, ρ r ≠ 0 → IsUnit r)
    (pos : 0 < Fintype.card α + Fintype.card β)
    (fin : Finite (Fiber (mapInputs ρ.toRingHom B))) : Fiber B ≃ UnmarkedFiber B :=
  Equiv.ofBijective _ (omitLines_bijective ρ hρ pos B fin)

end Schubert.Global
