module

public import Schubert.AnalyticTransfer
public import Schubert.AnalyticPlaneContinuity

@[expose] public section

/-!
# Passing from the independent frames to the entire transverse locus

No global basis, and no continuous global choice of a basis, is used.
The plane maps are continuous by their given columns. Surjectivity
of full-rank frame presentations and the path through independent
coordinates give a path in the true transverse locus from the image
of any independent frame to any requested base point.
-/

noncomputable section
namespace Schubert.Analytic
open Global FrameInputs Intrinsic

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}

theorem continuous_present : Continuous (present (α:=α) (β:=β) (a:=a)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro y
  exact continuousAt_grass (fun t : Good α β a => frame t.val i)
    (fun t => t.property.choose i) (fun _ => rfl) y
    (fun v => ((frame_motion (α:=α) (β:=β) (d:=fun j => Fintype.card β - a j) i v).comp
      (continuous_subtypeVal (p:=fun w => ∃ h : ∀ j, Function.Injective (frame w j),
        Transverse (a:=a) (inputPoints w h)))).continuousAt)

variable [Fintype ι] (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk hm cap total

theorem locus_connected : PathConnectedSpace (Locus α β a) := by
  have := good_connected hk hm cap total
  exact (present_surjective hk).pathConnectedSpace continuous_present

theorem continuous_toLocus : Continuous (toLocus hk hm cap total) :=
  continuous_present.comp (show Continuous (goodOfBase hk hm cap total)
    from continuous_subtypeVal.subtype_mk _)

theorem continuous_toIncidence (cov : IsCoveringMap (projection ℂ α β a)) :
    Continuous (toIncidence hk hm cap total) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact (continuous_toLocus hk hm cap total).comp cov.continuous
  apply continuous_iff_continuousAt.mpr
  intro z
  exact continuousAt_grass (fun t : Source ℂ α β a => ChartInputs.inc t.val.1.1.mulVecLin)
    (fun _ => ChartInputs.inc_injective _) (fun _ => rfl) z
    (fun v => (graph_motion v).continuousAt)

theorem unframed_full (cov : IsCoveringMap (projection ℂ α β a))
    (cov' : IsCoveringMap (project α β a))
    (y : Base ℂ α β a) (full : Function.Surjective (cov.monodromyPerm y))
    (B : Locus α β a) : Function.Surjective (cov'.monodromyPerm B) := by
  obtain ⟨p⟩ := (locus_connected hk hm cap total).joined (toLocus hk hm cap total y) B
  exact full_along_path cov' p (unframed_at hk hm cap total cov cov'
    (continuous_toIncidence hk hm cap total cov) (continuous_toLocus hk hm cap total) y full)

theorem unframed_action (cov : IsCoveringMap (projection ℂ α β a))
    (cov' : IsCoveringMap (project α β a))
    (y : Base ℂ α β a) (full : Function.Surjective (cov.monodromyPerm y))
    (B : Locus α β a) : Function.Surjective (action cov' B) :=
  action_full cov' B (unframed_full hk hm cap total cov cov' y full B)

end Schubert.Analytic
