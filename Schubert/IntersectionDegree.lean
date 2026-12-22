module

public import Schubert.IntersectionTransverse
public import Schubert.CycleDegree

@[expose] public section

/-!
# The determinantal intersection as a length-weighted zero-cycle
-/

noncomputable section
namespace Schubert.Intersection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open Global Relative

universe u

variable {k K α β ι : Type u} [Field k] [Field K]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (B : Inputs K α β (Model.inputRanks α β a))

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

variable [IsAlgClosed K]
    (tr : ∀ H : Solutions (Fintype.card α) (underlying B),
      (∀ i, Module.finrank K (H.val ⊓ (B i).toSubmodule : Submodule K _) = 1) ∧
        Intrinsic.Regular H.val (underlying B))

include hk cap total tr in
theorem cycle :
    letI := (etale B hk cap total tr).1
    letI := Cycles.finite_source (toField B)
    (∀ x : fiber B, Module.length ((fiber B).presheaf.stalk x)
      ((fiber B).presheaf.stalk x) = 1) ∧
    AlgebraicCycle.degree (toField B) (Cycles.fundamental (toField B)) =
      Nat.card (Solutions (Fintype.card α) (underlying B)) := by
  let := (etale B hk cap total tr).2.1
  let := (etale B hk cap total tr).1
  exact ⟨Cycles.stalk_length (toField B),
    (Cycles.degree (toField B)).trans (Nat.card_congr (sections B hk cap total tr))⟩

include hk hm cap total tr in
theorem degree [CharZero K] :
    letI := (etale B hk cap total tr).1
    letI := Cycles.finite_source (toField B)
    AlgebraicCycle.degree (toField B) (Cycles.fundamental (toField B)) =
      Divisorial.sheetCount K α β a hk :=
  (cycle B hk cap total tr).2.trans (Divisorial.transverse_count K hk hm cap total B tr).2

end Schubert.Intersection
