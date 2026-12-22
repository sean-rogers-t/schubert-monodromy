module

public import Schubert.AnalyticIncidenceCore
public import Schubert.AnalyticPlane

@[expose] public section

/-! # Covering of the transverse locus by actual solution planes -/

noncomputable section
namespace Schubert.Analytic
open Intrinsic Module Global

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

omit [Fintype ι] in
theorem available_columns (hk : 0 < Fintype.card α) :
    LocalInputColumns α β a := by
  intro i P
  apply local_columns (Fin (1 + (Fintype.card β - a i))) _ P
  rw [Fintype.card_fin,finrank_prod,finrank_pi,finrank_pi,Model.inputRanks]
  omega

/-- On the subspace of transverse input tuples, a constant finite
solution count suffices for an actual topological covering. -/
theorem transverse_cover (hk : 0 < Fintype.card α)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (d : ℕ) (count : ∀ B : Locus α β a,
      Finite (Solutions (Fintype.card α) (underlying B.val)) ∧
      Nat.card (Solutions (Fintype.card α) (underlying B.val)) = d) :
    IsCoveringMap (project α β a) :=
  transverse_cover_core cap total (available_columns hk)
    (fun dim F hf t hc => continuousAt_plane_range dim F hf t hc) d count

end Schubert.Analytic
