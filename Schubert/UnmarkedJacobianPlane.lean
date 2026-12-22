module

public import Schubert.UnmarkedJacobianRate

@[expose] public section

/-!
# Every velocity is realized by an actual lifted plane

For an ambient endomorphism A lifting a velocity, act on the constant
plane by 1 + εA. Its inverse is 1 − εA. This gives all Grassmannian
lifts because the membership criterion already gave injectivity.
-/

noncomputable section
namespace Schubert.FirstOrder
open Global Descent Witness DualNumber Intrinsic Module

universe u
variable {K α β : Type u} [Field K] [Fintype α] [Fintype β] {n : ℕ}

def stationary (H : Plane K α β n) : Lifts H :=
  ⟨mapPlane (algebraMap K K[ε]) H,dual_drop H⟩

theorem pure_mem (H : Plane K α β n) (x : H.toSubmodule) :
    pureVec x.val ∈ (stationary H).val.toSubmodule :=
  Submodule.subset_span ⟨x.val,x.property,rfl⟩

theorem velocity_stationary (H : Plane K α β n) : velocity (stationary H) = 0 := by
  apply LinearMap.ext
  intro x
  have mem : pair x.val 0 ∈ (stationary H).val.toSubmodule := by simpa [pair] using pure_mem H x
  have eq := (velocity_mem _ _ _ x.property).mp mem
  rw [map_zero] at eq
  exact eq.symm

variable (A : Op K α β)

def shift : Space K[ε] α β ≃ₗ[K[ε]] Space K[ε] α β :=
  let B := (ε : K[ε]) • mapEnd (algebraMap K K[ε]) A
  have nil (x) : B (B x) = 0 := by
    simp only [B,LinearMap.smul_apply,map_smul,smul_smul,← pow_two,eps_pow_two,zero_smul]
  LinearEquiv.ofLinearMap (LinearMap.id + B) (LinearMap.id - B)
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.id_apply,
        map_sub,nil,add_zero,add_sub_cancel_right])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.id_apply,
        map_add,nil,sub_zero,sub_add_cancel])

theorem shift_pure (x : Space K α β) : shift A (pureVec x) = pair x (A x) := by
  change pureVec x + (ε : K[ε]) • mapEnd (algebraMap K K[ε]) A (pureVec x) = _
  exact congrArg (fun z => pureVec x + (ε : K[ε]) • z)
    (mapEnd_apply (algebraMap K K[ε]) A _)

theorem shift_value (z : Space K[ε] α β) : value (shift A z) = value z := by
  change value (z + (ε : K[ε]) • mapEnd (algebraMap K K[ε]) A z) = _
  rw [map_add,value_eps,add_zero]

def moving (H : Plane K α β n) : Plane K[ε] α β n :=
  let U := (stationary H).val
  let Q := U.toSubmodule.map (shift A).toLinearMap
  let e := Submodule.Quotient.equiv U.toSubmodule Q (shift A) rfl
  { toSubmodule := Q
    finite_quotient := Module.Finite.equiv e
    projective_quotient := Module.Projective.of_equiv e
    rankAtStalk_eq := fun p => by
      rw [Module.rankAtStalk_eq_of_equiv e.symm]
      exact U.rankAtStalk_eq _ }

theorem moving_mem (H : Plane K α β n) (x : H.toSubmodule) :
    pair x.val (A x.val) ∈ (moving A H).toSubmodule :=
  ⟨_,pure_mem H x,shift_pure A x.val⟩

theorem moving_reduces (H : Plane K α β n) :
    mapPlane (dual K).toRingHom (moving A H) = H := by
  apply (mapPlane_eq_iff (dual K) _ _).mpr
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    change value (shift A z) ∈ H.toSubmodule
    rw [shift_value]
    exact reduced_member (stationary H) _ hz
  · intro x hx
    exact ⟨_,moving_mem A H ⟨x,hx⟩,value_pair _ _⟩

theorem velocity_surjective (H : Plane K α β n) :
    Function.Surjective (velocity (H:=H)) := by
  intro T
  obtain ⟨B,hB⟩ := lift_velocity H.toSubmodule T
  let L : Lifts H := ⟨moving B H,moving_reduces B H⟩
  refine ⟨L,LinearMap.ext fun x => ?_⟩
  have eq := (velocity_mem L _ _ x.property).mp (moving_mem B H x)
  exact eq.symm.trans (hB x)

def velocityEquiv (H : Plane K α β n) : Lifts H ≃ Velocity H.toSubmodule :=
  Equiv.ofBijective velocity ⟨velocity_injective H,velocity_surjective H⟩

end Schubert.FirstOrder
