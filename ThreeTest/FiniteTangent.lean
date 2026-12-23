module

public import ThreePlane.Fixed

@[expose] public section

/-!
Two independent finite-support tests for the divisorial argument.
There is no characteristic-zero, general-position, or nesting assumption.
Only the tangent tests at exact ranks are needed. This file imports
ThreePlane.Fixed alone, with no use of the derivation machinery.
-/

namespace ThreePlane.FiniteTest
open Module Submodule

variable {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {H P : Submodule K V} {F : ι → Submodule K V}
  {r : ι → ℕ} {k : ℕ}

def locus (F : ι → Submodule K V) (r : ι → ℕ) (k : ℕ) : Set (Submodule K V) :=
  {X | finrank K X = k ∧ ∀ i, r i ≤ finrank K ↥(X ⊓ F i)}

/-- Distinct solutions in a finite support cannot share a hyperplane. -/
theorem separation (hf : (locus F r k).Finite) (h : H ∈ locus F r k)
    (hp : P ∈ locus F r k) (hne : P ≠ H) :
    finrank K ↥(H ⊓ P) + 2 ≤ k := by
  by_contra! ht
  have hm : H ∈ fixedSupport (H ⊓ P) F r k := ⟨inf_le_left,h⟩
  exact hne (fixed_unique hm (by omega) (fixedSupport_finite _ hf) ⟨inf_le_right,hp⟩)

/-- A nonzero tangent to a finite support of rank inequalities has rank
at least two, even at a point where some inequalities are strict. -/
theorem tangent_bound (hf : (locus F r k).Finite) (h : H ∈ locus F r k)
    {φ : H →ₗ[K] V ⧸ H} (hn : φ ≠ 0)
    (ht : ∀ i, finrank K ↥(H ⊓ F i) = r i →
      ∀ x : H, (x : V) ∈ F i → φ x ∈ (F i).map H.mkQ) : 2 ≤ finrank K φ.range := by
  by_contra! hb
  let E := φ.ker.map H.subtype
  have hm : H ∈ fixedSupport E F r k := ⟨H.map_subtype_le _,h⟩
  have hr := φ.finrank_range_add_finrank_ker
  have hk : k ≤ finrank K E + 1 := by
    unfold E
    rw [finrank_map_subtype_eq]
    have := h.1
    omega
  apply hn
  refine fixed_tangent_zero hm hk (fixedSupport_finite _ hf) ?_ ht
  intro x hx
  obtain ⟨y, hy, eq⟩ := mem_map.mp hx
  exact (congrArg φ (Subtype.ext eq)).symm.trans (LinearMap.mem_ker.mp hy)

end ThreePlane.FiniteTest
