module

public import Schubert.FrameArcCover

@[expose] public section

/-! # The complete framed fiber at a branch value over any extension -/

noncomputable section
namespace Schubert.FrameArc
open FrameMap FrameInputs Intrinsic Matrix Reindex Augmented Global Module ChartInputs

variable {k K E α β ι : Type*} [Field k] [Field K] [Field E] [Algebra k K] [Algebra K E]
    [Fintype α] [Fintype β] [Fintype ι] [DecidableEq β] [DecidableEq ι] [CharZero K]
    {a : ι → ℕ} {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

theorem regular_other (h : Survives k e z) {w : SFrame E α β a}
    (same : forget w = mapTarget E (forget z)) (ne : w ≠ mapSource E z) :
    Function.Bijective (differential w) := by
  classical
  have dim := (sourceChange e w).finrank_eq.trans (targetChange w).finrank_eq.symm
  have sur : Function.Surjective (differential w) := by
    by_contra hn
    exact ne (h.unique_ramified w same hn)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩

theorem branch_bijective (h : Survives k e z) :
    Function.Bijective (framedSolution (mapTarget E (forget z)) (extended_frames h)) := by
  classical
  refine ⟨framedSolution_injective _ _ ?_,branch_surjective h⟩
  intro H
  let P := GrassField.ofSubmodule H.val (Fintype.card β) (by
    rw [H.property.1,finrank_prod,finrank_pi,finrank_pi])
  exact all_lines h E P H.property.2

/-- No restrictions on the competing planes, intersection coefficients
or pivots occur on the right. -/
def branch_equiv (h : Survives k e z) (E : Type*) [Field E] [Algebra K E] :
    {w : SFrame E α β a // forget w = mapTarget E (forget z)} ≃
      Solutions (Fintype.card α) (planes (mapTarget E (forget z))) :=
  Equiv.ofBijective _ (branch_bijective h)

end Schubert.FrameArc
