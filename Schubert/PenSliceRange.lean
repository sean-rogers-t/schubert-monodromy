module

public import Schubert.PenOrder

@[expose] public section

/-! # The transverse slice as an open subset of one Grassmannian

Projection onto the moving coordinate has inverse given by inserting
the fixed planes. Any point of the slice supplies the same stationary
coordinates for this insertion.
-/

noncomputable section
namespace Schubert.OneInput
open Analytic Global
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}

private theorem slice_update {F : Fixed α β a i} (b y : slice F) :
    Function.update b.val.val i (y.val.val i) = y.val.val := by
  funext j
  by_cases ji : j = i
  · subst j
    exact Function.update_self _ _ _
  · rw [Function.update_of_ne ji]
    exact Module.Grassmannian.ext ((b.property ⟨j,ji⟩).trans (y.property ⟨j,ji⟩).symm)

/-- The image contains exactly the moving planes giving a transverse input. -/
theorem slice_range (F : Fixed α β a i) (b : slice F) :
    Set.range (fun y : slice F => y.val.val i) =
      {M | Transverse (a:=a) (Function.update b.val.val i M)} := by
  ext M
  constructor
  · rintro ⟨y,rfl⟩
    change Transverse (a:=a) (Function.update b.val.val i (y.val.val i))
    rw [slice_update b y]
    exact y.val.property
  · intro hy
    have mem : (⟨Function.update b.val.val i M,hy⟩ : Locus α β a) ∈ slice F := by
      intro j
      change (Function.update b.val.val i M j.val).toSubmodule = _
      rw [Function.update_of_ne j.property]
      exact b.property j
    exact ⟨⟨_,mem⟩,Function.update_self i M b.val.val⟩

variable [Fintype ι] (hk : 0 < Fintype.card α) (cap : ∀ j, a j ≤ Fintype.card β)
    (total : ∑ j, a j = Fintype.card α * Fintype.card β)

include hk cap total in
/-- The topology of the slice agrees with that of the open subspace of
the Grassmannian of the moving plane. -/
theorem slice_open (F : Fixed α β a i) :
    Topology.IsOpenEmbedding (fun y : slice F => y.val.val i) := by
  cases isEmpty_or_nonempty ↥(slice F) with
  | inl h => exact Topology.IsOpenEmbedding.of_isEmpty _
  | inr h =>
    obtain ⟨b⟩ := h
    let f := fun y : slice F => y.val.val i
    let g := fun M => Function.update b.val.val i M
    have cf : Continuous f := (continuous_apply i).comp continuous_subtypeVal.subtypeVal
    have cg : Continuous g := (continuous_update
      (A := fun j => Descent.Plane ℂ α β (Model.inputRanks α β a j)) i).comp
        ((continuous_const (y := b.val.val)).prodMk continuous_id)
    have eq : g ∘ f = fun y : slice F => y.val.val := funext (slice_update b)
    refine ⟨Topology.IsEmbedding.of_comp cf cg ?_,?_⟩
    · rw [eq]
      exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    · rw [slice_range F b]
      exact (locus_open hk cap total).preimage cg

include hk cap total in
theorem slice_ambient (F : Fixed α β a i) (b : slice F) :
    Topology.IsOpenEmbedding (fun y : slice F => y.val.val i) ∧
    Set.range (fun y : slice F => y.val.val i) =
      {M | Transverse (a:=a) (Function.update b.val.val i M)} :=
  ⟨slice_open hk cap total F,slice_range F b⟩

end Schubert.OneInput
