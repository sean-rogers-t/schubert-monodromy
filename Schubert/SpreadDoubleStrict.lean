module

public import Schubert.SpreadDoubleUnique

@[expose] public section

/-! # Strictness of the fiber ideal at singular marked solutions -/

noncomputable section
namespace Schubert.SpreadDouble
open AlgebraicGeometry CategoryTheory Global Witness Relative Reindex
open FrameMap FrameInputs GrassIncidence Descent Augmented IsLocalRing Stalk FiberStalk

universe u
variable {K α β ι : Type u} [Field K] [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem regular_of_graph (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (dim : 0 < Fintype.card α + Fintype.card β)
    (t : Total K α β (Model.inputRanks α β a)) (z : SFrame K α β a)
    (hx : t.2.1.toSubmodule = Intrinsic.graph z)
    (hy : underlying t.1 = Intrinsic.planes (FrameMap.forget z))
    (inj : ∀ i, Function.Injective (frame (FrameMap.forget z) i))
    (lines : ∀ i, Module.finrank K
      (t.2.1.toSubmodule ⊓ (t.1 i).toSubmodule : Submodule K _) = 1)
    (nv : NoVertical (projection K α β a) (marked K (a:=a) t)) :
    Intrinsic.Regular t.2.1.toSubmodule (underlying t.1) := by
  classical
  let D := problem α β a
  let p := (D.source ↧K).symm t
  have hp : D.source _ p = t := Equiv.apply_symm_apply _ _
  have sol : (D.source _ p).2.1 = H z.1.1 := by
    apply Module.Grassmannian.ext
    rw [hp,H_eq_graph,hx]
  have cols (i : ι) : ((D.source _ p).1 i).toSubmodule =
      LinearMap.range (frameLin (FrameMap.forget z) i) := by
    rw [hp]
    exact congrFun hy i
  have ln : Model.LinePoint z := by
    intro i
    rw [← sol,← cols,hp]
    exact lines i
  have op : OpenTail z.1.1 (FrameMap.forget z) := by
    apply (incident_forget z).openTail inj
    intro i
    rw [LinearMap.graph_eq_range_prod]
    have li := ln i
    rw [H_eq_graph] at li
    exact li
  have tails (i : ι) : Function.Injective (z.2.2.2 i).mulVec := by
    obtain ⟨L,hl⟩ := op i
    rw [tail,FrameMap.forget,add_sub_cancel_left] at hl
    exact hl.injective
  obtain ⟨e⟩ := Augmented.exists_equiv a cap total
  have de := (sourceChange e z).finrank_eq.trans (targetChange z).finrank_eq.symm
  rw [hx,hy,← GrassField.surjective_iff,
    Intrinsic.intrinsic_iff z (marks_of_frames z inj) tails,
    ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank de]
  exact injective_of_noVertical z dim ln op inj D p sol cols
    (vertical_product D.proj (Spec ↧K) p _ (marked_absolute K (a:=a) t) nv)

theorem turn_vertical (p : Equiv.Perm (α ⊕ β))
    (t : Total K α β (Model.inputRanks α β a))
    (nv : NoVertical (projection K α β a) (marked K (a:=a) t)) :
    NoVertical (projection K α β a) (marked K (a:=a) (turnTotal p t)) := by
  intro v w hv hw he
  let j := turnMarked p.symm K a
  have cv : v ≫ j = w ≫ j := by
    apply nv
    · rw [← Category.assoc,hv,show j = _ from rfl,turn_marked,turnTotal_inverse]
    · rw [← Category.assoc,hw,show j = _ from rfl,turn_marked,turnTotal_inverse]
    · rw [Category.assoc,Category.assoc,show j ≫ projection K α β a = _ from
        turn_projection p.symm K a,← Category.assoc,← Category.assoc,he]
  exact (cancel_mono j).mp cv

theorem strict (hk : 0 < Fintype.card α) (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (t : Total K α β (Model.inputRanks α β a))
    (lines : ∀ i, Module.finrank K
      (t.2.1.toSubmodule ⊓ (t.1 i).toSubmodule : Submodule K _) = 1)
    (sing : ¬ Intrinsic.Regular t.2.1.toSubmodule (underlying t.1)) :
    ¬ maximalIdeal (ring (marked K (a:=a) t)) ≤
      kerFiber (marked K (a:=a) t) (projection K α β a) := by
  intro triv
  have hx : (marked K (a:=a) t ≫ projection K α β a) ≫ CategoryTheory.Limits.prod.fst = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((marked_field K t).trans (Spec.map_id _))
  have nv := unique_of_trivial _ _ _ hx triv
  obtain ⟨p,z,inj,hx,hy⟩ := turn_graph hk t
  apply sing
  rw [← turn_regular p t]
  exact regular_of_graph cap total (Nat.add_pos_left hk _) _ z hx (by rw [← hy]; rfl)
    inj (turn_lines p t lines) (turn_vertical p t nv)

end Schubert.SpreadDouble
