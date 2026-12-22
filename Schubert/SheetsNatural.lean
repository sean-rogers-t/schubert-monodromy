module

public import Schubert.SheetsChange

@[expose] public section

/-! # The natural unframed permutation action, before choosing any frames -/

noncomputable section
namespace Schubert.Sheets
open Intrinsic Global Descent

universe u

variable {L K α β ι : Type u} [Field L] [Field K] [Algebra L K]
  [Fintype α] [Fintype β] {c : ι → ℕ}

abbrev Over (K : Type u) [Field K] [Algebra L K] (B : Inputs L α β c) :=
  Solutions (Fintype.card α) (underlying (mapInputs (algebraMap L K) B))

abbrev Geometric (B : Inputs L α β c) := Over (AlgebraicClosure L) B

variable (dim : 0 < Fintype.card α + Fintype.card β) (B : Inputs L α β c)

def act (σ : K ≃ₐ[L] K) : Over K B → Over K B :=
  change dim _ σ.toAlgHom.toRingHom (by
    rw [← mapInputs_comp,show σ.toAlgHom.toRingHom.comp (algebraMap L K) = algebraMap L K from
      σ.toAlgHom.comp_algebraMap])

theorem act_plane (σ : K ≃ₐ[L] K) (P : Over K B) :
    plane (act dim B σ P) = mapPlane σ.toAlgHom.toRingHom (plane P) :=
  Module.Grassmannian.ext rfl

theorem act_one (P : Over K B) : act dim B 1 P = P := by
  apply plane_inj
  rw [act_plane]
  exact mapPlane_id _

theorem act_mul (σ τ : K ≃ₐ[L] K) (P : Over K B) :
    act dim B (σ * τ) P = act dim B σ (act dim B τ P) := by
  apply plane_inj
  rw [act_plane,act_plane,act_plane,← mapPlane_comp]
  rfl

def unframedAction : (K ≃ₐ[L] K) →* Equiv.Perm (Over K B) where
  toFun σ :=
    { toFun := act dim B σ
      invFun := act dim B σ⁻¹
      left_inv := fun P => by rw [← act_mul,inv_mul_cancel,act_one]
      right_inv := fun P => by rw [← act_mul,mul_inv_cancel,act_one] }
  map_one' := Equiv.Perm.ext (act_one dim B)
  map_mul' σ τ := Equiv.Perm.ext (act_mul dim B σ τ)

@[simp] theorem unframedAction_plane (σ : K ≃ₐ[L] K) (P : Over K B) :
    plane (unframedAction dim B σ P) = mapPlane σ.toAlgHom.toRingHom (plane P) :=
  act_plane dim B σ P

end Schubert.Sheets
