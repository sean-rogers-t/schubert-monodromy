module

public import Schubert.PieriDegree
public import Schubert.BranchClassification

@[expose] public section

/-! # Agreement of the Pieri and geometric degree-one criteria

The independent counts give the same answer to the question of
uniqueness. Equality of the untruncated counts in general is separate.
-/

noncomputable section
namespace Schubert.Pieri
open Divisorial

universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (K : Type u) [Field K] [CharZero K] {n : ℕ}

theorem geometric_comparison (e : Fin n ≃ ι)
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    let d := degree (Fintype.card α) (Fintype.card β) (a ∘ e)
    (d = 1 ↔ sheetCount K α β a hk = 1) ∧
    (1 < d ↔ (branchSet K α β a).Nonempty) ∧
    min d 2 = min (sheetCount K α β a hk) 2 := by
  obtain ⟨hp,hc⟩ := ordered_classification e pos cap total
  obtain ⟨sp,sc,sb⟩ := degree_classification K hk hm pos cap total
  have eq := hc.trans sc.symm
  refine ⟨eq,Iff.trans ?_ sb,?_⟩ <;> omega

end Schubert.Pieri
