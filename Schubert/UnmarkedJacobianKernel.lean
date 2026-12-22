module

public import Schubert.UnmarkedJacobianDeterminant
public import Schubert.SheetsChange

@[expose] public section

/-!
# The vertical tangent kernel of unmarked incidence

Take the full fiber over constant dual-number inputs. Every Grassmannian
lift of the solution plane is allowed, subject only to the unmarked
determinants. On the line-intersection locus this is exactly the kernel
of the simultaneous restriction map.
-/

noncomputable section
namespace Schubert.FirstOrder
open Global Descent Witness DualNumber Intrinsic Module

universe u
variable {K α β ι : Type u} [Field K] [Fintype α] [Fintype β]
    {n : ℕ} {c : ι → ℕ} (H : Plane K α β n) (B : Inputs K α β c)

/-- The based first-order fiber at H, defined by the unmarked equations. -/
abbrev Vertical :=
  {U : Lifts H // ∀ i, Determinantal U.val (mapPlane (algebraMap K K[ε]) (B i))}

variable (dim : 0 < Fintype.card α + Fintype.card β)
    (lines : ∀ i, finrank K (H.toSubmodule ⊓ (B i).toSubmodule : Submodule K _) = 1)

include dim lines

theorem vertical_iff (U : Lifts H) :
    (∀ i, Determinantal U.val (mapPlane (algebraMap K K[ε]) (B i))) ↔
      intersectionMap H.toSubmodule (underlying B) (velocity U) = 0 := by
  constructor
  · intro det
    funext i
    apply LinearMap.ext
    intro x
    have eq := (determinant_iff U (stationary (B i)) dim (lines i)).mp (det i)
      x.val x.property.1 x.property.2
    rw [velocity_stationary,LinearMap.zero_apply,map_zero] at eq
    exact eq
  · intro eq i
    apply (determinant_iff U (stationary (B i)) dim (lines i)).mpr
    intro x hx px
    rw [velocity_stationary,LinearMap.zero_apply,map_zero]
    change intersectionMap H.toSubmodule (underlying B) (velocity U) i ⟨x,hx,px⟩ = 0
    rw [eq]
    rfl

def kernelEquiv (dim : 0 < Fintype.card α + Fintype.card β)
    (lines : ∀ i, finrank K (H.toSubmodule ⊓ (B i).toSubmodule : Submodule K _) = 1) :
    Vertical H B ≃ LinearMap.ker (intersectionMap H.toSubmodule (underlying B)) :=
  Equiv.subtypeEquiv (velocityEquiv H) fun U => vertical_iff H B dim lines U

theorem rigid_iff :
    Subsingleton (Vertical H B) ↔ Function.Injective (intersectionMap H.toSubmodule (underlying B)) := by
  let e := kernelEquiv H B dim lines
  constructor
  · intro hs
    apply (injective_iff_map_eq_zero _).mpr
    intro T hT
    have eq : (⟨T,hT⟩ : LinearMap.ker (intersectionMap H.toSubmodule (underlying B))) = 0 :=
      e.symm.injective (Subsingleton.elim _ _)
    exact congrArg Subtype.val eq
  · intro inj
    refine ⟨fun U W => e.injective (Subtype.ext (inj ?_))⟩
    exact ((LinearMap.mem_ker.mp (e U).property).trans (LinearMap.mem_ker.mp (e W).property).symm)

end Schubert.FirstOrder

namespace Schubert.Analytic
open FirstOrder Intrinsic Global Module

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem transverse_iff_lines_rigid (hk : 0 < Fintype.card α)
    (cap : ∀ i, a i ≤ Fintype.card β) (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (B : Space α β a) :
    Transverse (a:=a) B ↔ ∀ H : Solutions (Fintype.card α) (underlying B),
      (∀ i, finrank ℂ (H.val ⊓ (B i).toSubmodule : Submodule ℂ _) = 1) ∧
      Subsingleton (Vertical (Sheets.plane H) B) := by
  have dim : finrank ℂ (Ambient ℂ α β) = Fintype.card α + Fintype.card β := by
    rw [finrank_prod,finrank_pi,finrank_pi]
  have rank (i) : finrank ℂ (underlying B i) + a i = Fintype.card β + 1 := by
    have h := GrassField.dimension (B i)
    rw [finrank_prod,finrank_pi,finrank_pi] at h
    unfold Model.inputRanks at h
    change finrank ℂ (B i).toSubmodule + a i = _
    have := cap i
    omega
  have positive := Nat.add_pos_left hk (Fintype.card β)
  apply forall_congr'
  intro H
  apply and_congr_right
  intro lines
  rw [rigid_iff _ _ positive lines]
  have eq := intersection_dimensions dim H.property.1 rank total lines
  exact (Iff.intro intersectionMap_surjective regular_of_intersectionMap).trans
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).symm

end Schubert.Analytic
