module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-!
# Normal directions to a fixed rank stratum

Restrict a variation of a linear map to the kernel, then pass to the quotient
by the image. Every map from the kernel to this quotient occurs. Its target
space therefore counts the independent linear conditions on the variation.
-/

open Module
namespace Schubert.Normal

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- Restrict a variation to the kernel of `M` and project to the cokernel. -/
def normalMap (M : X →ₗ[K] Y) :
    (X →ₗ[K] Y) →ₗ[K] (LinearMap.ker M →ₗ[K] Y ⧸ LinearMap.range M) where
  toFun D := (LinearMap.range M).mkQ.comp (D.comp (LinearMap.ker M).subtype)
  map_add' D E := by
    apply LinearMap.ext
    intro x
    exact map_add (LinearMap.range M).mkQ (D x) (E x)
  map_smul' c D := by
    apply LinearMap.ext
    intro x
    exact map_smul (LinearMap.range M).mkQ c (D x)

@[simp] theorem normalMap_apply (M D : X →ₗ[K] Y) (x : LinearMap.ker M) :
    normalMap M D x = (LinearMap.range M).mkQ (D x) := rfl

/-- Lift through the quotient, then extend from the kernel to the whole domain. -/
theorem normalMap_surjective (M : X →ₗ[K] Y) : Function.Surjective (normalMap M) := by
  intro A
  obtain ⟨L, hL⟩ := (LinearMap.range M).mkQ_surjective.surjective_linearMapComp_left A
  obtain ⟨D, hD⟩ := L.exists_extend
  refine ⟨D, ?_⟩
  change (LinearMap.range M).mkQ.comp (D.comp (LinearMap.ker M).subtype) = A
  rw [hD]
  exact hL

/-- The variation has zero normal component exactly when it carries the
kernel of the original map into the image of that map. -/
theorem normalMap_apply_eq_zero_iff (M D : X →ₗ[K] Y) :
    normalMap M D = 0 ↔ ∀ x ∈ LinearMap.ker M, D x ∈ LinearMap.range M := by
  constructor
  · intro h x hx
    exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun h ⟨x, hx⟩)
  · intro h
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h x x.property)

/-- All variations have zero normal component exactly at maps of maximal rank. -/
theorem normalMap_eq_zero_iff (M : X →ₗ[K] Y) :
    normalMap M = 0 ↔ Function.Injective M ∨ Function.Surjective M := by
  constructor
  · intro h
    by_cases hi : Function.Injective M
    · exact Or.inl hi
    right
    obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt LinearMap.ker_eq_bot.mp hi)
    intro y
    have hbot : x ∉ (⊥ : Submodule K X) := by simpa using hx₀
    obtain ⟨D, _, hD⟩ := (0 : (⊥ : Submodule K X) →ₗ[K] Y).exists_extend_of_notMem hbot y
    have hr := (normalMap_apply_eq_zero_iff M D).mp (DFunLike.congr_fun h D) x hx
    rw [hD] at hr
    exact hr
  · intro h
    apply LinearMap.ext
    intro D
    apply (normalMap_apply_eq_zero_iff M D).mpr
    intro x hx
    rcases h with hi | hs
    · rw [LinearMap.ker_eq_bot.mpr hi, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _
    · exact hs (D x)

variable [FiniteDimensional K X] [FiniteDimensional K Y]

/-- The normal dimension is the product of the two rank defects. -/
theorem normalMap_finrank (M : X →ₗ[K] Y) :
    finrank K (LinearMap.ker M →ₗ[K] Y ⧸ LinearMap.range M) =
      (finrank K Y - finrank K (LinearMap.range M)) *
      (finrank K X - finrank K (LinearMap.range M)) := by
  rw [Module.finrank_linearMap, ← M.finrank_range_add_finrank_ker,
    ← (LinearMap.range M).finrank_quotient_add_finrank,
    Nat.add_sub_cancel, Nat.add_sub_cancel_left, mul_comm]

/-- If both defects are positive, some variation has a nonzero normal component. -/
theorem normalMap_ne_zero (M : X →ₗ[K] Y)
    (hy : 0 < finrank K Y - finrank K (LinearMap.range M))
    (hx : 0 < finrank K X - finrank K (LinearMap.range M)) :
    normalMap M ≠ 0 := by
  have pos : 0 < finrank K (LinearMap.ker M →ₗ[K] Y ⧸ LinearMap.range M) := by
    rw [normalMap_finrank]
    exact Nat.mul_pos hy hx
  have := Module.finrank_pos_iff.mp pos
  exact LinearMap.ne_zero_of_surjective (normalMap_surjective M)

end Schubert.Normal
