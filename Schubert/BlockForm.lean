module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Module.Submodule.Ker

@[expose] public section

/-!
# Block form of the projection from the compatible velocities

The tangent equation is `L x = Θ y`. Given a linear section `S` of `Θ`,
the residual coordinate `y - S (Θ y)` lies in the kernel of `Θ`. It gives
the same extra coordinate on source and target. All maps are over the
base ring and require no choice of bases.
-/

namespace Schubert.BlockForm

variable {R X Y E : Type*} [Ring R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup E] [Module R E]
  (L : X →ₗ[R] E) (Θ : Y →ₗ[R] E) (S : E →ₗ[R] Y)

/-- The module of pairs satisfying the tangent equation. -/
def compatible : Submodule R (X × Y) :=
  LinearMap.ker (L.comp (LinearMap.fst R X Y) - Θ.comp (LinearMap.snd R X Y))

theorem mem_compatible (p : X × Y) : p ∈ compatible L Θ ↔ L p.1 = Θ p.2 := by
  rw [compatible, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- Projection to the velocity of the inputs. -/
def projection : compatible L Θ →ₗ[R] Y :=
  (LinearMap.snd R X Y).comp (compatible L Θ).subtype

variable (hs : Θ.comp S = LinearMap.id)

/-- Projection onto the kernel along the chosen section. -/
def residual (hs : Θ.comp S = LinearMap.id) : Y →ₗ[R] LinearMap.ker Θ :=
  (LinearMap.id - S.comp Θ).codRestrict _ fun y ↦ by
    change Θ (y - S (Θ y)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hs (Θ y)).symm

/-- Split the target using the section of the input map. -/
def targetEquiv (hs : Θ.comp S = LinearMap.id) : Y ≃ₗ[R] E × LinearMap.ker Θ where
  toLinearMap := Θ.prod (residual Θ S hs)
  invFun p := p.2.val + S p.1
  left_inv y := sub_add_cancel y (S (Θ y))
  right_inv p := by
    have first : Θ (p.2.val + S p.1) = p.1 := by
      rw [map_add, LinearMap.mem_ker.mp p.2.property, zero_add]
      exact DFunLike.congr_fun hs p.1
    refine Prod.ext first (Subtype.ext ?_)
    change p.2.val + S p.1 - S (Θ (p.2.val + S p.1)) = p.2.val
    rw [first, add_sub_cancel_right]

/-- The source keeps `x` and the residual part of `y`. Its inverse reconstructs
the omitted component of `y` using `L x`. -/
def sourceEquiv (hs : Θ.comp S = LinearMap.id) : compatible L Θ ≃ₗ[R] X × LinearMap.ker Θ where
  toLinearMap := ((LinearMap.fst R X Y).comp (compatible L Θ).subtype).prod
    ((residual Θ S hs).comp (projection L Θ))
  invFun p := ⟨(p.1, (targetEquiv Θ S hs).symm (L p.1, p.2)), by
    apply (mem_compatible L Θ _).mpr
    exact (congrArg Prod.fst ((targetEquiv Θ S hs).apply_symm_apply (L p.1, p.2))).symm⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change (targetEquiv Θ S hs).symm (L p.val.1, (targetEquiv Θ S hs p.val.2).2) = p.val.2
    rw [(mem_compatible L Θ _).mp p.property]
    exact (targetEquiv Θ S hs).symm_apply_apply p.val.2
  right_inv p := by
    refine Prod.ext rfl ?_
    have second := congrArg Prod.snd ((targetEquiv Θ S hs).apply_symm_apply (L p.1, p.2))
    exact second

/-- The coordinate changes intertwine the projection and the block map. -/
theorem intertwines :
    (targetEquiv Θ S hs).toLinearMap.comp (projection L Θ) =
      (L.prodMap (LinearMap.id : LinearMap.ker Θ →ₗ[R] LinearMap.ker Θ)).comp
        (sourceEquiv L Θ S hs).toLinearMap := by
  apply LinearMap.ext
  intro p
  exact Prod.ext ((mem_compatible L Θ _).mp p.property).symm rfl

/-- In these coordinates the projection is the direct sum of `L` and the identity. -/
theorem block_form :
    ((targetEquiv Θ S hs).toLinearMap.comp (projection L Θ)).comp
        (sourceEquiv L Θ S hs).symm.toLinearMap =
      L.prodMap (LinearMap.id : LinearMap.ker Θ →ₗ[R] LinearMap.ker Θ) := by
  rw [intertwines L Θ S hs]
  apply LinearMap.ext
  intro p
  exact congrArg (L.prodMap LinearMap.id) ((sourceEquiv L Θ S hs).apply_symm_apply p)

end Schubert.BlockForm
