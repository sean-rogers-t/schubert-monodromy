module

public import Schubert.UnmarkedJacobianDual

@[expose] public section

/-!
# The velocity of an arbitrary dual-number plane

A split projection extracts its normal component. For each lifted
plane the resulting linear map is characterized by the membership of
all vectors x + εy, independently of the projection.
-/

noncomputable section
namespace Schubert.FirstOrder
open Global Descent Witness DualNumber Intrinsic Module

universe u
variable {K α β : Type u} [Field K] [Fintype α] [Fintype β] {n : ℕ}

abbrev Lifts (H : Plane K α β n) :=
  {L : Plane K[ε] α β n // mapPlane (dual K).toRingHom L = H}

variable {H : Plane K α β n} (L : Lifts H)

theorem reduced_member (z : Space K[ε] α β) (h : z ∈ L.val.toSubmodule) :
    value z ∈ H.toSubmodule := by
  rw [← L.property]
  exact Submodule.subset_span ⟨z,h,rfl⟩

theorem value_residual (x : Space K α β) :
    value (residualProj L.val (pureVec x)) = 0 ↔ x ∈ H.toSubmodule := by
  have eq : value (residualProj L.val (pureVec x)) =
      mapEnd (dual K).toRingHom (residualProj L.val) x :=
    (mapEnd_apply (dual K).toRingHom (residualProj L.val) (pureVec x)).symm
  rw [eq,← LinearMap.mem_ker,ker_mapEnd_residualProj,L.property]

theorem eps_mem (x : Space K α β) :
    (ε : K[ε]) • pureVec x ∈ L.val.toSubmodule ↔ x ∈ H.toSubmodule := by
  rw [← ker_residualProj,LinearMap.mem_ker,map_smul,eps_zero,value_residual]

def residualLift : Space K α β →ₗ[K] Space K[ε] α β where
  toFun x := residualProj L.val (pureVec x)
  map_add' x y := by rw [map_add,map_add]
  map_smul' c x := by
    have smul (z : Space K[ε] α β) : c • z = algebraMap K K[ε] c • z := by
      exact Prod.ext (funext fun i => Algebra.smul_def c (z.1 i))
        (funext fun j => Algebra.smul_def c (z.2 j))
    rw [map_smul,smul,map_smul]
    exact (smul _).symm

def velocity : Velocity H.toSubmodule :=
  H.toSubmodule.mkQ.comp ((-rate).comp ((residualLift L).comp H.toSubmodule.subtype))

theorem velocity_mem (x y : Space K α β) (hx : x ∈ H.toSubmodule) :
    pair x y ∈ L.val.toSubmodule ↔
      H.toSubmodule.mkQ y = velocity L ⟨x,hx⟩ := by
  let z := residualProj L.val (pureVec x)
  have hz : value z = 0 := (value_residual L x).mpr hx
  have eq : pair x y - (pureVec x - z) = (ε : K[ε]) • pureVec (y + rate z) := by
    apply ext <;> simp [hz]
  have mem : pureVec x - z ∈ L.val.toSubmodule := residualProj_mem L.val _
  rw [← L.val.toSubmodule.sub_mem_iff_left mem,eq,eps_mem]
  change y + rate z ∈ H.toSubmodule ↔
    Submodule.Quotient.mk y = Submodule.Quotient.mk (-rate z)
  rw [Submodule.Quotient.eq,sub_neg_eq_add]

theorem mem_iff (x y : Space K α β) :
    pair x y ∈ L.val.toSubmodule ↔
      ∃ hx : x ∈ H.toSubmodule, H.toSubmodule.mkQ y = velocity L ⟨x,hx⟩ := by
  constructor
  · intro h
    have hx : x ∈ H.toSubmodule := (value_pair x y) ▸ reduced_member L _ h
    exact ⟨hx,(velocity_mem L _ _ hx).mp h⟩
  · rintro ⟨hx,h⟩
    exact (velocity_mem L _ _ hx).mpr h

theorem velocity_injective (H : Plane K α β n) :
    Function.Injective (velocity (H:=H)) := by
  intro L N eq
  apply Subtype.ext
  apply Grassmannian.ext
  apply Submodule.ext
  intro z
  obtain ⟨x,y,rfl⟩ : ∃ x y, pair x y = z := ⟨_,_,pair_eta z⟩
  rw [mem_iff,mem_iff,eq]

end Schubert.FirstOrder
