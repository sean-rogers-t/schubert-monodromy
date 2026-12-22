module

public import Schubert.ModelComparison

@[expose] public section

/-! # Frames for all target points over fields -/

noncomputable section
namespace Schubert.Reindex
open Module FrameMap FrameInputs Global Intrinsic
variable {K α β ι : Type*} [Field K] [Fintype α] [Fintype β]


/-- Pick isomorphisms from the prescribed column spaces onto all the
given subspaces. The first column is separate even for maximal conditions. -/
theorem exists_inputFrames {a : ι → ℕ} (hk : 0 < Fintype.card α)
    (B : Inputs K α β (Model.inputRanks α β a)) :
    ∃ (y : Target K α β (fun i => Fintype.card β - a i))
      (inj : ∀ i, Function.Injective (frame y i)), inputPoints y inj = B := by
  let d := fun i => Fintype.card β - a i
  have ranks (i : ι) :
      finrank K (K × (Fin (d i) → K)) = finrank K (B i).toSubmodule := by
    have h : finrank K (B i).toSubmodule + (Fintype.card α + Fintype.card β -
        (1 + (Fintype.card β - a i))) =
        finrank K ((α → K) × (β → K)) := GrassField.dimension (B i)
    rw [finrank_prod,finrank_pi,finrank_pi] at h
    rw [finrank_prod,finrank_self,finrank_pi,Fintype.card_fin]
    unfold d
    omega
  let e := fun i => LinearEquiv.ofFinrankEq _ _ (ranks i)
  let L : Columns K α β d := fun i => (B i).toSubmodule.subtype.comp (e i).toLinearMap
  let y := packColumns L
  have eq : frame y = L := frame_pack L
  have inj (i : ι) : Function.Injective (frame y i) := by
    rw [eq]
    exact (B i).toSubmodule.subtype_injective.comp (e i).injective
  refine ⟨y,inj,?_⟩
  funext i
  apply Grassmannian.ext
  change LinearMap.range (frame y i) = (B i).toSubmodule
  rw [eq]
  simp only [L,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]

end Schubert.Reindex
