module

public import Schubert.Witness
public import Schubert.AtlasIncidence
public import Schubert.AllLines

@[expose] public section

/-! # A marked point on the glued incidence scheme

Full projected tails and nonzero marks imply one-dimensional
intersections at this solution. They make no assertion about the other
solutions over the same target point.
-/

noncomputable section
namespace Schubert.Witness
open AlgebraicGeometry CategoryTheory Module FrameMap FrameInputs Intrinsic Global
open GrassIncidence Atlas

universe u
variable {K α β ι : Type u} [Field K] [Fintype α] [Fintype β] {a : ι → ℕ}
    (z : SFrame K α β a)

theorem H_eq_graph : (H z.1.1).toSubmodule = graph z := by
  ext x
  rw [mem_H, mem_graph]
  exact sub_eq_zero.symm

theorem lines_at (marks : ∀ i, z.2.1 i ≠ 0)
    (tails : ∀ i, Function.Injective (z.2.2.2 i).mulVec) : Model.LinePoint z := by
  intro i
  rw [H_eq_graph]
  exact graph_line z marks tails i

theorem open_at (tails : ∀ i, Function.Injective (z.2.2.2 i).mulVec) :
    OpenTail z.1.1 (forget z) := by
  intro i
  have hi : Function.Injective (tail z.1.1 (forget z) i) := by
    rw [tail,FrameMap.forget,add_sub_cancel_left]
    exact tails i
  obtain ⟨L,hL⟩ := (tail z.1.1 (forget z) i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨L,fun x => DFunLike.congr_fun hL x⟩

/-- Give the scheme point the intrinsic line of intersection for each mark. -/
def markedData (inj : ∀ i, Function.Injective (frame (forget z) i))
    (dim : 0 < Fintype.card α + Fintype.card β) (lines : Model.LinePoint z) :
    Total K α β (Model.inputRanks α β a) :=
  ⟨inputPoints (forget z) inj, H z.1.1, fun i =>
    ⟨GrassField.ofSubmodule
      ((H z.1.1).toSubmodule ⊓ LinearMap.range (frameLin (forget z) i)) _ (by
        rw [lines i,finrank_prod,finrank_pi,finrank_pi]
        exact Nat.add_sub_of_le dim), le_rfl⟩⟩

variable [Finite ι]

abbrev scheme (α β : Type u) [Fintype α] [Fintype β] {ι : Type u}
    [Finite ι] (a : ι → ℕ) := incidenceModel α β (Model.inputRanks α β a)

def markedPoint (inj : ∀ i, Function.Injective (frame (forget z) i))
    (dim : 0 < Fintype.card α + Fintype.card β) (lines : Model.LinePoint z) :
    Spec ↧K ⟶ (scheme α β a).X :=
  ((scheme α β a).source _).symm (markedData z inj dim lines)

variable (inj : ∀ i, Function.Injective (frame (forget z) i))
    (dim : 0 < Fintype.card α + Fintype.card β) (lines : Model.LinePoint z)

theorem source_marked :
    (scheme α β a).source _ (markedPoint z inj dim lines) = markedData z inj dim lines :=
  Equiv.apply_symm_apply _ _

theorem target_marked :
    (scheme α β a).target _ (markedPoint z inj dim lines ≫ incidence α β (Model.inputRanks α β a)) =
      inputPoints (forget z) inj := by
  rw [show incidence α β (Model.inputRanks α β a) = (scheme α β a).proj from rfl,
    Model.proj_apply, source_marked]
  rfl

end Schubert.Witness
