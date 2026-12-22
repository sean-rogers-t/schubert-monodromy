module

public import Schubert.EtaleTestExtension
public import Schubert.EtaleTestInjective
public import Schubert.FiniteDescent

@[expose] public section

/-! # Exact detection of the étale locus in a graph frame

For each field-valued marked solution with one-dimensional intersections,
étaleness at this point is equivalent to intrinsic regularity. The chart
is used to test the differential only. Neither finiteness of the fiber
nor generic hypotheses on the input tuple are needed.
-/

noncomputable section
namespace Schubert.Relative
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Global Witness
open FrameMap FrameInputs GrassIncidence Descent Augmented

universe u
variable (k : Type u) [Field k] {K α β ι : Type u} [Field K] [Algebra k K]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem etale_iff_regular_graph (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (dim : 0 < Fintype.card α + Fintype.card β)
    (t : Total K α β (Model.inputRanks α β a)) (z : SFrame K α β a)
    (hx : t.2.1.toSubmodule = Intrinsic.graph z)
    (hy : underlying t.1 = Intrinsic.planes (FrameMap.forget z))
    (inj : ∀ i, Function.Injective (frame (FrameMap.forget z) i))
    (lines : ∀ i, Module.finrank K
      (t.2.1.toSubmodule ⊓ (t.1 i).toSubmodule : Submodule K _) = 1) :
    (∃ U : (Marked k α β a).Opens,
      Set.range (marked k (a:=a) t) ⊆ U ∧ Etale (U.ι ≫ projection k α β a)) ↔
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
  constructor
  · rintro ⟨U,hu,he⟩
    have nv := etale_noVertical _ _ U hu he
    exact injective_of_noVertical z dim ln op inj D p sol cols
      (vertical_product D.proj (Spec ↧k) p _ (marked_absolute k (a:=a) t) nv)
  · intro reg
    have lifts := local_lift_of_injective z dim ln e reg op inj D p sol cols
    have := projection_finite_presentation k α β a
    exact etale_over_extension k (projection k α β a) _
      (local_lifts_pullback lifts (down k α β a) _ (marked_absolute k (a:=a) t))
      prod.fst (marked_field k (a:=a) t)

end Schubert.Relative
