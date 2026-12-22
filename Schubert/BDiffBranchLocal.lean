module

public import Schubert.BDiffEven

@[expose] public section

/-! # Local extension for a pair of conjugate points

A possible simple pole in F cancels between F(s) and F(-s). The
transformed second coordinate s F(-s) detects this pole bound exactly.
-/

noncomputable section
namespace Schubert.BHol
open Filter Topology

theorem extends_square_iff {f : ℂ → ℂ} :
    Extends (fun t => f (t^2)) ↔ Extends f := by
  refine ⟨Extends.square,?_⟩
  rintro ⟨u,au,eq⟩
  have a : AnalyticAt ℂ (fun t : ℂ => t^2) 0 := analyticAt_id.pow 2
  have z : (0 : ℂ)^2 = 0 := zero_pow two_ne_zero
  have tend : Tendsto (fun t : ℂ => t^2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (show Tendsto (fun t : ℂ => t^2) (𝓝 0) (𝓝 0) by
        simpa only [z] using a.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact pow_ne_zero 2 ht
  exact ⟨_,au.comp_of_eq a z,eq.comp_tendsto tend⟩

private theorem neg_lim : Tendsto (fun t : ℂ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).neg
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact neg_ne_zero.mpr ht

theorem extends_reflect {F : ℂ → ℂ} (h : Extends (fun t => t * F t)) :
    Extends (fun t => t * F (-t)) := by
  obtain ⟨u,au,eq⟩ := h
  have a : AnalyticAt ℂ (fun t : ℂ => -t) 0 := analyticAt_id.neg
  refine ⟨fun t => -u (-t),(au.comp_of_eq a neg_zero).neg,?_⟩
  filter_upwards [eq.comp_tendsto neg_lim] with t hu
  change -t * F (-t) = u (-t) at hu
  rw [← hu,neg_mul,neg_neg]

theorem extends_pair {F : ℂ → ℂ} (h : Extends (fun t => t * F t)) :
    Extends (fun t => F t + F (-t)) := by
  obtain ⟨u,au,eq⟩ := h
  have a : AnalyticAt ℂ (fun t : ℂ => -t) 0 := analyticAt_id.neg
  have av := au.dslope 0
  refine ⟨fun t => dslope u 0 t + dslope u 0 (-t),av.fun_add (av.comp_of_eq a neg_zero),?_⟩
  filter_upwards [eq,eq.comp_tendsto neg_lim,self_mem_nhdsWithin] with t hp hm hn
  have dp := sub_smul_dslope u 0 t
  have dm := sub_smul_dslope u 0 (-t)
  simp only [sub_zero,smul_eq_mul] at dp dm
  change t * F t = u t at hp
  change -t * F (-t) = u (-t) at hm
  apply mul_left_cancel₀ (show t ≠ 0 from hn)
  linear_combination hp - hm - dp + dm

theorem extends_reflect_iff {F : ℂ → ℂ} :
    Extends (fun t => t * F (-t)) ↔ Extends (fun t => t * F t) := by
  refine ⟨fun h => ?_,extends_reflect⟩
  simpa only [neg_neg] using (extends_reflect (F := fun t => F (-t)) h)

end Schubert.BHol
