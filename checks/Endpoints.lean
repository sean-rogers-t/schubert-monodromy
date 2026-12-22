import Schubert

/-!
A consumer check of the one-input statement. Request a permutation of
subspaces. Read back a single base loop and continuous paths of actual
solutions over that same loop with exactly the specified endpoints.
-/

open Schubert Schubert.Global Schubert.OneInput
open scoped unitInterval
noncomputable section
namespace PencilReview

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    {i : ι} {P : PenFlag.Flag ℂ α β a i} {d : ℕ}

theorem endpoints (h : PencilTheorem P d) (b : ordinaryBase P)
    (permute : Equiv.Perm (Solutions (Fintype.card α) (underlying b.val.val))) :
    ∃ γ : Path b b, ∀ H : Solutions (Fintype.card α) (underlying b.val.val),
      ∃ L : C(I,Total P), (∀ t, projection P (L t) = (γ t).val) ∧
        (L 0).val.2.toSubmodule = H.val ∧ (L 1).val.2.toSubmodule = (permute H).val := by
  obtain ⟨_,c,full⟩ := h.monodromy
  let e := sheets P b
  let tau := e.trans (permute.trans e.symm)
  obtain ⟨u,hu⟩ := (full b).2.2.1 tau
  let w : Path.Homotopic.Quotient b b := u.asHom
  have perm : c.monodromy w = ⇑tau :=
    congrArg (fun t : Equiv.Perm (restriction P ⁻¹' {b}) => (t : _ → _)) hu
  clear_value w
  obtain ⟨γ⟩ := w
  change c.monodromy (.mk γ) = ⇑tau at perm
  refine ⟨γ,fun H => ?_⟩
  let y := e.symm H
  let W := c.liftPath γ.toContinuousMap y.val (γ.source.trans y.property.symm)
  let L : C(I,Total P) := ⟨fun t => (W t).val, W.continuous.subtypeVal⟩
  refine ⟨L,fun t => ?_,?_,?_⟩
  · have hl : restriction P ∘ W = γ := c.liftPath_lifts ..
    exact congrArg Subtype.val (congrFun hl t)
  · have start : W 0 = y.val := c.liftPath_zero ..
    change (W 0).val.val.2.toSubmodule = _
    rw [start]
    exact congrArg Subtype.val (e.apply_symm_apply H)
  · have finish : e (c.monodromy (.mk γ) y) = permute H := by
      rw [perm]
      simp [tau,y]
    exact congrArg Subtype.val finish

end PencilReview

#print axioms PencilReview.endpoints
