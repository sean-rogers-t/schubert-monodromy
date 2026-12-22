module

public import Schubert.BHolData
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

/-! # Descending a double zero along a square -/

noncomputable section
namespace Schubert.BHol
open Filter Topology
open scoped Classical

theorem square_near {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (0:ℂ), P (z^2)) :
    ∀ᶠ t in 𝓝 (0:ℂ), P t := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (pow_pos hr 2)] with t ht
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq t (n:=2) zero_lt_two
  rw [Metric.mem_ball,dist_zero_right,← hz,norm_pow,sq_lt_sq₀ (norm_nonneg _) hr.le] at ht
  rw [← hz]
  exact sub (show z ∈ Metric.ball (0:ℂ) r by simpa [Metric.mem_ball] using ht)

theorem descend {g u : ℂ → ℂ} (au : AnalyticAt ℂ u 0) (nu : u 0 ≠ 0)
    (eq : ∀ᶠ s in 𝓝[≠] (0 : ℂ), g (s^2) = s^2 * u s) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), g t = t * v t := by
  let f := Function.update g 0 0
  have f0 : f 0 = 0 := Function.update_self ..
  have all : (f ∘ (fun s : ℂ => s^2)) =ᶠ[𝓝 0] (fun s => s^2*u s) := by
    filter_upwards [eventually_nhdsWithin_iff.mp eq] with t h
    by_cases ht : t = 0
    · simp [ht,f0]
    simp only [Function.comp_apply,f,Function.update_of_ne (pow_ne_zero 2 ht),h ht]
  have df : HasDerivAt f (u 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    intro S hS
    apply eventually_nhdsWithin_iff.mpr
    apply square_near
    filter_upwards [all,au.continuousAt hS] with s hs h hs'
    have he : f (s^2) = _ := hs
    have nz : s^2 ≠ 0 := hs'
    change u s ∈ S at h
    simpa only [Set.mem_ofPred_eq,zero_add,f0,sub_zero,smul_eq_mul,he,inv_mul_cancel_left₀ nz] using h
  have af : AnalyticAt ℂ f 0 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    apply square_near
    have a : AnalyticAt ℂ (f ∘ (fun s : ℂ => s^2)) 0 :=
      ((analyticAt_id.pow 2).fun_mul au).congr all.symm
    filter_upwards [a.eventually_analyticAt] with s h
    by_cases hs : s = 0
    · rw [hs,zero_pow two_ne_zero]
      exact df.differentiableAt
    have ne : deriv (fun z : ℂ => z^2) s ≠ 0 := by
      rw [(hasDerivAt_pow 2 s).deriv]
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ hs)
    exact ((analyticAt_comp_iff_of_deriv_ne_zero (analyticAt_id.pow 2) ne).mp h).differentiableAt
  refine ⟨dslope f 0,af.dslope _,by rwa [dslope_same,df.deriv],?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have nt : t ≠ 0 := ht
  simpa only [f0,sub_zero,smul_eq_mul,show f t = g t from Function.update_of_ne nt ..]
    using (sub_smul_dslope f 0 t).symm

end Schubert.BHol
