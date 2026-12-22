module

public import Schubert.EtaleTest
public import Schubert.TurnGraph

@[expose] public section

/-! # The intrinsic étaleness criterion at arbitrary field-valued solutions -/

noncomputable section
namespace Schubert.Relative
open AlgebraicGeometry CategoryTheory Global Reindex

universe u
variable (k : Type u) [Field k] {K α β ι : Type u} [Field K] [Algebra k K]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem etale_iff_regular (hk : 0 < Fintype.card α)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (dim : 0 < Fintype.card α + Fintype.card β)
    (t : Total K α β (Model.inputRanks α β a))
    (lines : ∀ i, Module.finrank K
      (t.2.1.toSubmodule ⊓ (t.1 i).toSubmodule : Submodule K _) = 1) :
    (∃ U : (Relative.Marked k α β a).Opens,
      Set.range (marked k (a:=a) t) ⊆ U ∧ Etale (U.ι ≫ projection k α β a)) ↔
      Intrinsic.Regular t.2.1.toSubmodule (underlying t.1) := by
  obtain ⟨p,z,inj,hx,hy⟩ := turn_graph hk t
  rw [← etale_turn_iff p k t,← turn_regular p t]
  exact etale_iff_regular_graph k cap total dim _ z hx (by rw [← hy]; rfl) inj (turn_lines p t lines)

end Schubert.Relative
