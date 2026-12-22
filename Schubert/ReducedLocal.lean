module

public import Schubert.ReducedCoordinates

@[expose] public section

/-! # Parameters of a marked point over a local ring

Lift the solution basis first. Lift the mark *inside the given line*,
then write that chosen vector in the lifted basis. Thus the two incidence
relations hold already over the original ring, not only its residue field.
No exact-intersection assumption is made.
-/

noncomputable section
namespace Schubert.Parametric
open Module Global Descent IsLocalRing

variable {α β ι R K : Type*} [Fintype α] [Fintype β] [CommRing R] [Field K]
  {a : ι → ℕ}

theorem presentation_lift (hk : 0 < Fintype.card α)
    (T : Total R α β (Model.inputRanks α β a)) (ρ : R →+* K)
    (sur : Function.Surjective ρ) (hu : ∀ r, ρ r ≠ 0 → IsUnit r) :
    ∃ x : Idx α β a → R, Presents x T := by
  obtain ⟨y,hy⟩ := exists_presentation hk (mapTotal ρ T)
  obtain ⟨v,_,hv⟩ := lift_spanning_columns ρ sur hu T.2.1 (solutionColumns y)
    hy.sol (solution_dim _)
  have markmem (i : ι) :
      mark y i ∈ (mapPlane ρ (T.2.2 i).val).toSubmodule := by
    rw [show (mapPlane ρ (T.2.2 i).val).toSubmodule = _ from hy.line i]
    exact Submodule.subset_span ⟨(),rfl⟩
  choose z hz rz using fun i => lift_vector ρ sur (T.2.2 i).val (mark y i) (markmem i)
  have mem (i : ι) := (T.2.2 i).property (hz i)
  have gen (i : ι) : z i ∈ LinearMap.range (columns v) := by
    rw [columns_span,← hv]
    exact (mem i).1
  choose w hw using fun i => LinearMap.mem_range.mp (gen i)
  have colmem (i : ι) (j : Fin (Fintype.card β - a i)) :
      inputColumns y i (.inr j) ∈ (mapPlane ρ (T.1 i)).toSubmodule := by
    rw [show (mapPlane ρ (T.1 i)).toSubmodule = _ from hy.inp i]
    exact Submodule.subset_span ⟨_,rfl⟩
  choose t ht rt using fun i j =>
    lift_vector ρ sur (T.1 i) (inputColumns y i (.inr j)) (colmem i j)
  obtain ⟨x,hx,hm,hi⟩ := pack a v w t
  have em (i : ι) : mark x i = z i := (hm i).trans (hw i)
  have il (i : ι) : mapAmbient ρ ∘ lineColumns x i = lineColumns y i :=
    funext fun _ => by change mapAmbient ρ (mark x i) = mark y i; rw [em,rz]
  have ib (i : ι) : mapAmbient ρ ∘ inputColumns x i = inputColumns y i := by
    funext j
    rw [hi,em]
    cases j with
    | inl => exact rz i
    | inr r => exact rt i r
  refine ⟨x,?_,?_,?_⟩
  · rw [hx,hv]
  · intro i
    apply span_of_full_rank ρ hu
    · intro j
      change mark x i ∈ _
      rw [em]
      exact hz i
    · rw [il]
      exact hy.line i
    · rw [line_dim (by omega),Fintype.card_unit]
  · intro i
    apply span_of_full_rank ρ hu
    · intro j
      rw [hi,em]
      cases j with
      | inl => exact (mem i).2
      | inr r => exact ht i r
    · rw [ib]
      exact hy.inp i
    · rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
      exact input_dim hk (mapTotal ρ T) i

theorem local_presentation [IsLocalRing R] (hk : 0 < Fintype.card α)
    (T : Total R α β (Model.inputRanks α β a)) :
    ∃ x : Idx α β a → R, Presents x T :=
  presentation_lift hk T (residue R) residue_surjective
    (fun r => (residue_ne_zero_iff_isUnit r).mp)

end Schubert.Parametric
