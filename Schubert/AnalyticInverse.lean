module

public import Schubert.AnalyticDifferential
public import Schubert.AnalyticSwap

@[expose] public section

noncomputable section
namespace Schubert.Analytic
open FrameMap Intrinsic FrameInputs

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}


theorem inverse (α β : Type) [Fintype α] [Fintype β] {ι : Type} [Fintype ι] (a : ι → ℕ) :
    RegularInverse α β a := by
  intro z h
  obtain ⟨e,mem,he⟩ := coord_inverse z h
  let s : SFrame ℂ α β a ≃ₜ Src α β a :=
    (sEquiv (a:=a)).toContinuousLinearEquiv.toHomeomorph
  let t : TargetSpace α β a ≃ₜ Tgt α β a :=
    (tEquiv (a:=a)).toContinuousLinearEquiv.toHomeomorph
  refine ⟨s.toOpenPartialHomeomorph.trans (e.trans t.symm.toOpenPartialHomeomorph),
    ⟨trivial,mem,trivial⟩,?_⟩
  funext w
  change forget w = t.symm (e (s w))
  rw [← he]
  change _ = (tEquiv (a:=a)).symm (tEquiv (a:=a)
    (forget ((sEquiv (a:=a)).symm (sEquiv (a:=a) w))))
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

end Schubert.Analytic
