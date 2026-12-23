module

public import Schubert.InertiaCard
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
A conditional transition from the finite-algebra point count to
the actual permutation action. This separate module uses the eight
previously checked inertia modules and no special Schubert result.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Cover

open Equiv Module
open scoped TensorProduct

section Permutation

variable {G Z : Type*} [Group G] (ρ : G →* Perm Z)

def Twice : Prop :=
  ∀ a b c d : Z, a ≠ b → c ≠ d → ∃ σ, ρ σ a = c ∧ ρ σ b = d

def HasSwap : Prop :=
  ∃ (σ : G) (u v : Z), u ≠ v ∧ ρ σ u = v ∧ ρ σ v = u ∧
    ∀ z, z ≠ u → z ≠ v → ρ σ z = z

theorem symmetric [Finite Z] (d : Twice ρ) (s : HasSwap ρ) :
    Function.Surjective ρ := by
  classical
  obtain ⟨σ, u, v, huv, hu, hv, hf⟩ := s
  have he : ρ σ = swap u v := by
    apply Perm.ext
    intro z
    by_cases hz : z = u
    · rw [hz, swap_apply_left, hu]
    by_cases hvz : z = v
    · rw [hvz, swap_apply_right, hv]
    exact (hf z hz hvz).trans (swap_apply_of_ne_of_ne hz hvz).symm
  have swap_mem (x y : Z) (hne : x ≠ y) : ∃ g, ρ g = swap x y := by
    obtain ⟨τ, hx, hy⟩ := d u v x y huv hne
    refine ⟨τ * σ * τ⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, he, mul_swap_eq_swap_mul, mul_inv_cancel_right, hx, hy]
  intro f
  induction f using Perm.swap_induction_on with
  | one => exact ⟨1, map_one ρ⟩
  | swap_mul f x y hxy ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨τ, hτ⟩ := swap_mem x y hxy
    exact ⟨τ * g, by rw [map_mul, hτ, hg]⟩

end Permutation

variable (R S F E Ω : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Field F] [Algebra R F] [Field E] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- The algebraic permutation action on the geometric generic fiber. -/
def genericAction : (E ≃ₐ[F] E) →* Perm (S →ₐ[R] E) where
  toFun σ := {
    toFun := fun f => (σ.restrictScalars R).toAlgHom.comp f
    invFun := fun f => (σ.symm.restrictScalars R).toAlgHom.comp f
    left_inv := fun f => AlgHom.ext fun x => σ.symm_apply_apply (f x)
    right_inv := fun f => AlgHom.ext fun x => σ.apply_symm_apply (f x)
  }
  map_one' := rfl
  map_mul' _ _ := rfl

variable [IsDomain R] [IsDomain S] [Module.Finite R S] [FaithfulSMul R S]
  [IsIntegrallyClosed R] [IsIntegrallyClosed S] [Module.Free R S]
  [CharZero F] [IsFractionRing R F] [IsAlgClosure F E]
  [Field Ω] [Algebra R Ω] [IsAlgClosed Ω] [CharZero Ω]

/-- The rank and point count are required at a single specialization. -/
theorem swap_of_length (h : Nat.card (S →ₐ[R] Ω) + 1 = finrank Ω (Ω ⊗[R] S)) :
    HasSwap (genericAction R S F E) ∧ Finite (S →ₐ[R] E) := by
  have hc : Nat.card (S →ₐ[R] Ω) + 1 = Nat.card (S →ₐ[R] E) := by
    rw [Schubert.Inertia.card R S F E, h, finrank_baseChange]
  exact ⟨Schubert.Inertia.affine_transposition R S F E Ω hc,
    Nat.finite_of_card_ne_zero (by rw [← hc]; exact Nat.succ_ne_zero _)⟩

end ThreePlane.Cover
