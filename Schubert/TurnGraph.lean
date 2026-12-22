module

public import Schubert.TurnOpen
public import Schubert.GenericRegularChange
public import Schubert.SourceFamily

@[expose] public section

/-! # Every marked solution admits a graph presentation after a permutation -/

noncomputable section
namespace Schubert.Reindex
open CategoryTheory AlgebraicGeometry Relative Global Module FrameMap FrameInputs Intrinsic

universe u
variable {K α β ι : Type u} [Field K] [Fintype α] [Fintype β] {a : ι → ℕ}
    (p : Equiv.Perm (α ⊕ β))

omit [Fintype α] [Fintype β] in
theorem rearrange_inj {d : ι → ℕ} (y : Target K α β d)
    (inj : ∀ i, Function.Injective (frame y i)) (q : Cols d) (i : ι) :
    Function.Injective (frame (rearrange y p q) i) := by
  have e := congrFun (rearrange_planes y p q) i
  have dim := congrArg (fun W : Submodule K (Ambient K α β) => finrank K W) e
  change finrank K (frame (rearrange y p q) i).range =
    finrank K ((frame y i).range.map (Reindex.rows K p).toLinearMap) at dim
  rw [LinearEquiv.finrank_map_eq,LinearMap.finrank_range_of_inj (inj i)] at dim
  have b := (frame (rearrange y p q) i).finrank_range_add_finrank_ker
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

theorem rearrange_inputs {d : ι → ℕ} (y : Target K α β d)
    (inj : ∀ i, Function.Injective (frame y i)) (q : Cols d) :
    inputPoints (rearrange y p q) (rearrange_inj p y inj q) =
      turnInputs p (inputPoints y inj) :=
  funext fun i => Grassmannian.ext (congrFun (rearrange_planes y p q) i)

theorem turn_graph (hk : 0 < Fintype.card α)
    (T : Total K α β (Model.inputRanks α β a)) :
    ∃ (r : Equiv.Perm (α ⊕ β)) (z : SFrame K α β a)
      (inj : ∀ i, Function.Injective (frame (forget z) i)),
      (turnTotal r T).2.1.toSubmodule = graph z ∧
      inputPoints (forget z) inj = (turnTotal r T).1 := by
  obtain ⟨y,inj,hy⟩ := exists_inputFrames hk T.1
  have he : underlying T.1 = planes y := by rw [← hy]; rfl
  let H : Solutions (Fintype.card α) (planes y) := ⟨T.2.1.toSubmodule,solution_dim _,by
    rw [← he]; exact solution_meets (by omega) T.2⟩
  obtain ⟨L⟩ := marks_nonempty H
  obtain ⟨r,q,z,h⟩ := presents y ⟨H,L⟩
  have hi : ∀ i, Function.Injective (frame (forget z) i) := by
    rw [h.1]; exact rearrange_inj r y inj q
  refine ⟨r,z,hi,h.2.1,?_⟩
  have eq := rearrange_inputs r y inj q
  rw [hy] at eq
  exact (show inputPoints (forget z) hi =
    inputPoints (rearrange y r q) (rearrange_inj r y inj q) by congr 1; exact h.1).trans eq

theorem turn_regular (T : Total K α β (Model.inputRanks α β a)) :
    Regular (turnTotal p T).2.1.toSubmodule (underlying (turnTotal p T).1) ↔
    Regular T.2.1.toSubmodule (underlying T.1) :=
  regular_change (Reindex.rows K p) T.2.1.toSubmodule (underlying T.1)

theorem turn_lines {c : ι → ℕ} (T : Total K α β c)
    (lines : ∀ i, finrank K (T.2.1.toSubmodule ⊓ (T.1 i).toSubmodule : Submodule K _) = 1)
    (i : ι) :
    finrank K ((turnTotal p T).2.1.toSubmodule ⊓
      ((turnTotal p T).1 i).toSubmodule : Submodule K _) = 1 := by
  change finrank K ((turn p T.2.1).toSubmodule ⊓ (turn p (T.1 i)).toSubmodule :
    Submodule K _) = 1
  rw [turn_submodule,turn_submodule,← Submodule.map_inf _ (Reindex.rows K p).injective,
    LinearEquiv.finrank_map_eq]
  exact lines i

end Schubert.Reindex
