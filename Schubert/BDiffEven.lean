module

public import Schubert.BDiffData
public import Schubert.BHolEven

@[expose] public section

/-! # Extension across the base of a double cover -/

noncomputable section
namespace Schubert.BHol
open Filter Topology

theorem Extends.square {f : ℂ → ℂ} (h : Extends (fun z => f (z^2))) : Extends f := by
  obtain ⟨u,au,eq⟩ := h
  let c := 1 - u 0
  have ne : u 0 + c ≠ 0 := by simp [c]
  have hv : ∀ᶠ t in 𝓝[≠] (0:ℂ), (t^2) * (f (t^2) + c) = t^2 * (u t + c) := by
    filter_upwards [eq] with t ht
    rw [ht]
  obtain ⟨v,av,_,e⟩ := descend (g:=fun z => z * (f z + c)) (au.fun_add analyticAt_const) ne hv
  refine ⟨fun t => v t - c,av.fun_sub analyticAt_const,?_⟩
  filter_upwards [e,eventually_mem_nhdsWithin] with t he ht
  exact eq_sub_of_add_eq (mul_left_cancel₀ (show t ≠ 0 from ht) he)

end Schubert.BHol
