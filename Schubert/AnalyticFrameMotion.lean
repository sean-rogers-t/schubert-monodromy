module

public import Schubert.AnalyticBasePath
public import Schubert.AnalyticPlaneBasic

@[expose] public section

/-! # Continuity of matrix evaluation on the input and graph columns -/

noncomputable section
namespace Schubert.Analytic
open Global Module FrameMap FrameInputs Intrinsic

variable {α β ι : Type} {d : ι → ℕ}

theorem frame_motion (i : ι) (v : ℂ × (Fin (d i) → ℂ)) :
    Continuous (fun y : Target ℂ α β d => frame y i v) := by
  rcases v with ⟨t,v⟩
  simp only [frame_apply]
  refine Continuous.prodMk ?_ ?_
  · have h : Continuous (fun y : Target ℂ α β d => y.2.1 i) :=
      (continuous_apply i).comp continuous_snd.fst
    have h' : Continuous (fun y : Target ℂ α β d => y.2.2.1 i) :=
      (continuous_apply i).comp continuous_snd.snd.fst
    exact (h.const_smul t).add (h'.matrix_mulVec continuous_const)
  have h : Continuous (fun y : Target ℂ α β d => y.1 i) :=
    (continuous_apply i).comp continuous_fst
  have h' : Continuous (fun y : Target ℂ α β d => y.2.2.2 i) :=
    (continuous_apply i).comp continuous_snd.snd.snd
  exact (h.const_smul t).add (h'.matrix_mulVec continuous_const)

variable [Fintype α] [Fintype β] {a : ι → ℕ}

theorem graph_motion (v : α → ℂ) :
    Continuous (fun z : Source ℂ α β a => ChartInputs.inc z.val.1.1.mulVecLin v) := by
  simp only [ChartInputs.inc_apply,Matrix.mulVecLin_apply]
  exact continuous_const.prodMk (continuous_subtypeVal.fst.fst.matrix_mulVec continuous_const)

theorem continuous_project :
    Continuous (project α β a) := continuous_subtypeVal.fst

end Schubert.Analytic
