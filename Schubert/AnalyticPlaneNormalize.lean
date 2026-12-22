module

public import Schubert.AnalyticPlanePivot

@[expose] public section

/-! # Normalized charts descend through the frame quotient -/

noncomputable section
namespace Schubert.Analytic
open Module Topology Filter

variable {J V W T : Type*} [Fintype J] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [TopologicalSpace T] {n : ℕ}

namespace Plane

variable (R : V →L[ℂ] D V n)
open scoped Classical

def normalized (F : Frames V n) : D V n →L[ℂ] V :=
  F.val.comp (Ring.inverse (R.comp F.val))

theorem normalized_left {F : Frames V n} (h : Good R (span F)) (c : D V n) :
    R (normalized R F c) = c :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel _ ((good_unit R F).mp h)) c

theorem normalized_mem (F : Frames V n) (c : D V n) :
    normalized R F c ∈ (span F).toSubmodule := ⟨_,rfl⟩

theorem normalized_cont {F : Frames V n} (h : Good R (span F)) :
    ContinuousAt (normalized R) F := by
  have hc : Continuous (fun G : Frames V n => R.comp G.val) :=
    continuous_const.clm_comp continuous_subtypeVal
  have hi : ContinuousAt Ring.inverse (R.comp F.val) :=
    NormedRing.inverse_continuousAt ((good_unit R F).mp h).unit
  exact continuous_subtypeVal.continuousAt.clm_comp (hi.comp (f:=fun G : Frames V n => R.comp G.val) hc.continuousAt)

def pick (P : Module.Grassmannian ℂ V n) : D V n →L[ℂ] V :=
  if Good R P then normalized R (rep P) else (rep P).val

theorem pick_left {P : Module.Grassmannian ℂ V n} (h : Good R P) (c : D V n) :
    R (pick R P c) = c := by
  rw [pick,ite_eq_left h]
  exact normalized_left R (F:=rep P) (by rwa [show span (rep P) = P from (span_surj P).choose_spec]) c

theorem pick_mem (P : Module.Grassmannian ℂ V n) (c : D V n) : pick R P c ∈ P.toSubmodule := by
  rw [← range_rep P,pick]
  split
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem pick_inj (P : Module.Grassmannian ℂ V n) : Function.Injective (pick R P) := by
  by_cases h : Good R P
  · exact Function.LeftInverse.injective (pick_left R h)
  · rw [pick,ite_eq_right h]
    exact (rep P).property.1

theorem pick_range (P : Module.Grassmannian ℂ V n) :
    LinearMap.range (pick R P).toLinearMap = P.toSubmodule := by
  by_cases h : Good R P
  · apply le_antisymm
    · rintro _ ⟨c,rfl⟩
      exact pick_mem _ _ _
    · intro x hx
      exact ⟨R x,h (pick_mem R P (R x)) hx (pick_left R h _)⟩
  · rw [pick,ite_eq_right h]
    exact range_rep P

theorem pick_span {F : Frames V n} (h : Good R (span F)) :
    pick R (span F) = normalized R F := by
  apply ContinuousLinearMap.ext
  intro c
  exact h (pick_mem R _ c) (normalized_mem R F c)
    ((pick_left R h c).trans (normalized_left R h c).symm)

theorem open_on_good {s : Set (D V n →L[ℂ] V)} (hs : IsOpen s) :
    IsOpen {P | Good R P ∧ pick R P ∈ s} := by
  apply isOpen_coinduced.mpr
  apply isOpen_iff_mem_nhds.mpr
  intro F hf
  change Good R (span F) ∧ pick R (span F) ∈ s at hf
  have he : ∀ᶠ G in 𝓝 F, Good R (span G) :=
    continuous_span.continuousAt ((good_open R).mem_nhds hf.1)
  have ho : ∀ᶠ G in 𝓝 F, normalized R G ∈ s := normalized_cont R hf.1
    (hs.mem_nhds (by rw [← pick_span R hf.1]; exact hf.2))
  filter_upwards [he,ho] with G hG hS
  exact ⟨hG,by rw [pick_span R hG]; exact hS⟩

theorem pick_cont {P : Module.Grassmannian ℂ V n} (h : Good R P) :
    ContinuousAt (pick R) P := by
  apply tendsto_nhds.mpr
  intro s ho hs
  exact Filter.Eventually.mono ((open_on_good R ho).mem_nhds (show Good R P ∧ _ from ⟨h,hs⟩))
    fun _ hx => hx.2

end Plane
end Schubert.Analytic
