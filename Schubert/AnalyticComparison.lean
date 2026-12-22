module

public import Schubert.AnalyticFamily

@[expose] public section

/-!
# Continuous passage from complex points to the parameter scheme

On a neighborhood of a tuple of input planes choose one fixed
complement per factor. The normalized planes give points over the
continuous-function ring on this neighborhood. Evaluation of its
spectrum recovers the requested comparison map on the neighborhood.
No complex-algebraic comparison theorem is assumed.
-/

noncomputable section
namespace Schubert.Analytic
open Global

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem continuous_inputPoint :
    Continuous (inputPoint (α:=α) (β:=β) (a:=a)) := by
  apply continuous_iff_continuousAt.mpr
  intro B
  choose R hR using fun i => Plane.retraction (B i)
  let U : Set (Space α β a) :=
    ⋂ i, (fun P => P i) ⁻¹' {Q | Plane.Good (R i) Q}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    (Plane.good_open (R i)).preimage (continuous_apply i)
  have hb : B ∈ U := Set.mem_iInter.mpr hR
  let b : U := ⟨B,hb⟩
  choose P hP using fun i => Plane.family b (fun t : U => t.val i)
    ((continuous_apply i).comp continuous_subtypeVal) (R i)
      (fun t => Set.mem_iInter.mp t.property i)
  have h : ContinuousOn (inputPoint (a:=a)) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : U.domRestrict (inputPoint (a:=a)) =
        fun t : U => inputPoint (a:=a) (mapInputs (evalAt t).toRingHom P) := by
      funext t
      exact congrArg (inputPoint (a:=a)) (funext fun i => (hP i t).symm)
    rw [eq]
    exact continuous_family (a:=a) P
  exact h.continuousAt (ho.mem_nhds hb)

theorem continuous_input :
    Continuous (fun B : Space α β a =>
      Relative.input ℂ (a:=a) B (IsLocalRing.closedPoint ℂ)) :=
  continuous_inputPoint

end Schubert.Analytic
