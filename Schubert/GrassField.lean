module

public import Schubert.GrassGraph
public import Schubert.Intrinsic

@[expose] public section

/-!
# Grassmannian points and incidence velocities over a field

Mathlib indexes a Grassmannian by the rank of the quotient. Over a
field this gives the codimension of the represented subspace. Compatible
velocities of the solution and the inputs form a linear subspace. The
projection keeps just the input velocities.
-/

noncomputable section
namespace Schubert.GrassField
open Module Intrinsic

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

section Dimension
variable [FiniteDimensional K V] {n : ℕ}

theorem dimension (P : Module.Grassmannian K V n) :
    finrank K P.toSubmodule + n = finrank K V := by
  have rank := P.rankAtStalk_eq ⟨⊥, inferInstance⟩
  rw [Module.rankAtStalk_eq_finrank_of_free] at rank
  change finrank K (V ⧸ P.toSubmodule) = n at rank
  have h := P.toSubmodule.finrank_quotient_add_finrank
  rw [rank, add_comm] at h
  exact h

/-- A subspace of codimension n determines a point of quotient rank n. -/
def ofSubmodule (P : Submodule K V) (n : ℕ) (h : finrank K P + n = finrank K V) :
    Module.Grassmannian K V n where
  toSubmodule := P
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq p := by
    rw [Module.rankAtStalk_eq_finrank_of_free]
    change finrank K (V ⧸ P) = n
    apply Nat.add_left_cancel (n := finrank K P)
    rw [h, add_comm, Submodule.finrank_quotient_add_finrank]

@[simp] theorem ofSubmodule_toSubmodule (P : Submodule K V) (n : ℕ)
    (h : finrank K P + n = finrank K V) :
    (ofSubmodule P n h).toSubmodule = P := rfl

/-- No restriction on n is needed since both types are empty if n is too large. -/
def subspaceEquiv (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (n : ℕ) :
    Module.Grassmannian K V n ≃ {P : Submodule K V // finrank K P + n = finrank K V} where
  toFun P := ⟨P.toSubmodule, dimension P⟩
  invFun P := ofSubmodule P.val n P.property
  left_inv _ := Module.Grassmannian.ext rfl
  right_inv _ := rfl

end Dimension

variable (H : Submodule K V) (P : ι → Submodule K V)

/-- Velocities agree on every intersection after passage to the common quotient. -/
def compatible : Submodule K (Velocity H × (∀ i, Velocity (P i))) where
  carrier := {u | ∀ i (x : V) (h : x ∈ H) (p : x ∈ P i),
    Submodule.factor (show H ≤ H ⊔ P i from le_sup_left) (u.1 ⟨x,h⟩) =
      Submodule.factor (show P i ≤ H ⊔ P i from le_sup_right) (u.2 i ⟨x,p⟩)}
  zero_mem' := by
    intro i x h p
    simp
  add_mem' := by
    intro u v hu hv i x h p
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, LinearMap.add_apply,
      map_add, hu i x h p, hv i x h p]
  smul_mem' := by
    intro c u hu i x h p
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, LinearMap.smul_apply,
      map_smul, hu i x h p]

def projection : compatible H P →ₗ[K] (∀ i, Velocity (P i)) :=
  (LinearMap.snd K _ _).comp (compatible H P).subtype

@[simp] theorem projection_apply (u : compatible H P) : projection H P u = u.val.2 := rfl

theorem surjective_iff : Function.Surjective (projection H P) ↔ Intrinsic.Regular H P := by
  constructor
  · intro onto Y
    obtain ⟨u, rfl⟩ := onto Y
    exact ⟨u.val.1, u.property⟩
  · intro reg Y
    obtain ⟨T, hT⟩ := reg Y
    exact ⟨⟨(T, Y), hT⟩, rfl⟩

end Schubert.GrassField
