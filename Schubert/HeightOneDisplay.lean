module

public import Schubert.HeightOneGraphLift

@[expose] public section

/-! # Lifting an entire graph frame through a local test -/

noncomputable section
namespace Schubert.Divisorial
open Module Global Descent FrameMap FrameInputs Intrinsic GrassIncidence Reindex

universe u
variable {α β ι R K : Type u} [CommRing R] [Field K] [Fintype α] [Fintype β] {a : ι → ℕ}

/-- First lift a prescribed graph and all its input frames. Then recover
the marked coefficients using the chosen lines. In particular no assertion
about base change of intersections is required. -/
theorem lift_display (ρ : R →+* K) (sur : Function.Surjective ρ)
    (hu : ∀ r, ρ r ≠ 0 → IsUnit r) (D : Data R α β a) (z : SFrame K α β a)
    (h : Displays (mapTotal ρ D) z) (inj : ∀ i, Function.Injective (frame (forget z) i)) :
    ∃ w : SFrame R α β a, sourceMap ρ w = z ∧ Displays D w := by
  obtain ⟨Y,hY,redY⟩ := lift_solution ρ sur hu D.2.1 z.1.1 h.graph
  have e : mapInputs ρ D.1 = inputPoints (forget z) inj :=
    funext fun i => Grassmannian.ext (h.planes i)
  obtain ⟨F,hF,mem⟩ := lift_prescribed_frame ρ sur D.1 _ inj e
  obtain ⟨B,hB⟩ := frame_planes ρ hu F (hF.symm ▸ inj)
  have span (i : ι) : (D.1 i).toSubmodule = LinearMap.range (frameLin F i) := by
    have ge : B i = D.1 i := Atlas.grass_eq_of_le _ _ (by rw [hB]; exact mem i)
    exact ge ▸ hB i
  have ex (i : ι) : ∃ l, ρ ∘ l = z.1.2 i ∧
      frameLin F i (1,-l) ∈ (D.2.2 i).val.toSubmodule := by
    apply lift_normalized_mark ρ sur hu i
    · rw [← span]
      exact (D.2.2 i).property.trans inf_le_right
    · rw [hF]
      exact inj i
    · rw [hF]
      change displayedMark z i ∈ ((mapTotal ρ D).2.2 i).val.toSubmodule
      rw [h.lines]
      exact Submodule.subset_span (Set.mem_singleton _)
  choose l hl mark using ex
  have inc : Incident Y l F := by
    intro i
    apply (mem_H _ _).mp
    rw [← hY]
    exact ((D.2.2 i).property (mark i)).1
  let M : Incidence R α β (fun i => Fintype.card β - a i) := ⟨((Y,l),F),inc⟩
  let w := incidenceEquiv.symm M
  have hw : forget w = F := forget_incidenceEquiv_symm M
  have red : sourceMap ρ w = z := by
    apply incidenceEquiv.injective
    apply Subtype.ext
    rw [incidenceEquiv_apply,incidenceEquiv_apply,forget_sourceMap,hw,hF]
    exact Prod.ext (Prod.ext redY (funext hl)) rfl
  obtain ⟨C,hC⟩ := displays_of_special ρ hu w (red.symm ▸ inj)
  have eq : C = D := by
    apply total_ext
    · funext i
      apply Grassmannian.ext
      rw [hC.planes,hw,span]
    · exact hC.graph.trans hY.symm
    · intro i
      apply Atlas.grass_eq_of_le
      rw [hC.lines,Submodule.span_singleton_le_iff_mem,displayedMark,hw]
      exact mark i
  exact ⟨w,red,eq ▸ hC⟩

end Schubert.Divisorial
