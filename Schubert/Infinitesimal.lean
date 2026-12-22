module

public import Schubert.Budget
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

/-!
# Differentiating matrices at a field-valued generic point

For Mx = 0, differentiating over the ground field gives
(dM)x = −M(dx). Every such dM has zero normal component.
-/

namespace Schubert.Infinitesimal
open Module Normal

variable {k K I J P Q : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype J] [DecidableEq J]

/-- Directional derivative of every matrix entry, expressed without
choosing any bases other than the coordinate functions. -/
def Entries (D : Derivation k K K) (M A : (J → K) →ₗ[K] (I → K)) : Prop :=
  ∀ i j, D (M (Pi.single j 1) i) = A (Pi.single j 1) i

private theorem expand (M : (J → K) →ₗ[K] (I → K)) (x : J → K) (i : I) :
    M x i = ∑ j, x j * M (Pi.single j 1) i := by
  have he : ∑ j, x j • (Pi.single j 1 : J → K) = x := by
    funext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  conv => lhs; rw [← he]
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

theorem Entries.product_rule {D : Derivation k K K} {M A : (J → K) →ₗ[K] (I → K)}
    (h : Entries D M A) (x : J → K) (i : I) :
    D (M x i) = A x i + M (D ∘ x) i := by
  rw [expand M x, expand A x, expand M (D ∘ x), map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D.leibniz, h i j, smul_eq_mul, smul_eq_mul, Function.comp_apply,
    mul_comm (M (Pi.single j 1) i)]

theorem Entries.zero_normal {D : Derivation k K K} {M A : (J → K) →ₗ[K] (I → K)}
    (h : Entries D M A) : normalMap M A = 0 := by
  apply (normalMap_apply_eq_zero_iff _ _).mpr
  intro x hx
  refine ⟨-(D ∘ x), ?_⟩
  rw [map_neg]
  funext i
  have e := h.product_rule x i
  rw [LinearMap.mem_ker.mp hx, Pi.zero_apply, map_zero] at e
  exact (eq_neg_of_add_eq_zero_left e.symm).symm

variable [Fintype P] [Fintype Q] [DecidableEq Q] [Fintype I]

/-- The ambient coordinate tangent space contains the kernel of one
functional after projection to two disjoint sets of matrix entries. -/
def TangentPair (k : Type*) [Field k] [Algebra k K]
    (M : (J → K) →ₗ[K] (I → K)) (N : (Q → K) →ₗ[K] (P → K)) : Prop :=
  ∃ L : (((J → K) →ₗ[K] (I → K)) × ((Q → K) →ₗ[K] (P → K))) →ₗ[K] K,
    ∀ d, L d = 0 → ∃ D : Derivation k K K, Entries D M d.1 ∧ Entries D N d.2

theorem TangentPair.defect_le {M : (J → K) →ₗ[K] (I → K)}
    {N : (Q → K) →ₗ[K] (P → K)} (h : TangentPair k M N) :
    defect M + defect N ≤ 1 := by
  obtain ⟨L,hL⟩ := h
  apply two_blocks M N L
  intro d hd
  obtain ⟨D,hM,hN⟩ := hL d hd
  exact ⟨hM.zero_normal,hN.zero_normal⟩

end Schubert.Infinitesimal
