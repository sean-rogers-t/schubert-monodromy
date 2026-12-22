module

public import Schubert.BFormTransport
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

/-! # Centered changes of graph coordinates and orders of one-forms

The transition has an invertible linear term. Under pullback the coefficient
is composed with the transition and multiplied by its derivative, so its
signed order is unchanged.
-/

noncomputable section
namespace Schubert.BForm
open Filter Topology BGen

section
variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace Y] {H : Y → Submodule ℂ V} {x y z : Y}

/-- Chart transition derivatives compose on triple overlaps. -/
theorem transition_deriv (P : Patch E H x) (Q : Patch E H y) (R : Patch E H z)
    {t : ℂ} (hp : t ∈ P.e.target) (hq : P.e.symm t ∈ Q.e.source)
    (hr : P.e.symm t ∈ R.e.source) :
    deriv (R.e ∘ P.e.symm) t =
      deriv (R.e ∘ Q.e.symm) (Q.e (P.e.symm t)) * deriv (Q.e ∘ P.e.symm) t := by
  have hpq : t ∈ (P.e.symm.trans Q.e).source := ⟨hp,hq⟩
  have apq : AnalyticAt ℂ (Q.e ∘ P.e.symm) t := P.transition Q t hpq
  have aqr : AnalyticAt ℂ (R.e ∘ Q.e.symm) ((Q.e ∘ P.e.symm) t) :=
    Q.transition R _ ⟨Q.e.map_source hq,by
      change Q.e.symm (Q.e (P.e.symm t)) ∈ R.e.source
      rwa [Q.e.left_inv hq]⟩
  have eq : R.e ∘ P.e.symm =ᶠ[𝓝 t] (R.e ∘ Q.e.symm) ∘ (Q.e ∘ P.e.symm) := by
    filter_upwards [(P.e.symm.trans Q.e).open_source.mem_nhds hpq] with u hu
    exact congrArg R.e (Q.e.left_inv hu.2).symm
  rw [eq.deriv_eq,deriv.scomp t aqr.differentiableAt apq.differentiableAt,smul_eq_mul,mul_comm]
  rfl

theorem transition_ne (P : Patch E H x) (Q : Patch E H y)
    {t : ℂ} (hp : t ∈ P.e.target) (hq : P.e.symm t ∈ Q.e.source) :
    deriv (Q.e ∘ P.e.symm) t ≠ 0 := by
  have e : P.e ∘ P.e.symm =ᶠ[𝓝 t] id := by
    filter_upwards [P.e.open_target.mem_nhds hp] with u hu
    exact P.e.right_inv hu
  have h := transition_deriv P Q P hp hq (P.e.map_target hp)
  rw [e.deriv_eq,deriv_id] at h
  intro hn
  rw [hn,mul_zero] at h
  exact one_ne_zero h

end

theorem pullback_order {f g φ : ℂ → ℂ} {n : ℤ} (aφ : AnalyticAt ℂ φ 0)
    (hφ : φ 0 = 0) (dφ : deriv φ 0 ≠ 0)
    (hg : ∀ᶠ t in 𝓝 (0 : ℂ), g t = f (φ t) * deriv φ t)
    {u : ℂ → ℂ} (au : AnalyticAt ℂ u 0) (nu : u 0 ≠ 0)
    (hu : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = t ^ n * u t) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), g t = t ^ n * v t := by
  have av := aφ.dslope 0
  have nv : dslope φ 0 0 ≠ 0 := by rwa [dslope_same]
  have factor (t : ℂ) : φ t = t * dslope φ 0 t := by
    simpa only [hφ,sub_zero,smul_eq_mul] using (sub_smul_dslope φ 0 t).symm
  have ht : Tendsto φ (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [hφ] using aφ.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := {0}ᶜ))
    filter_upwards [(av.continuousAt.eventually_ne nv).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t hv nt
    change φ t ≠ 0
    rw [factor]
    exact mul_ne_zero nt hv
  refine ⟨fun t => dslope φ 0 t ^ n * u (φ t) * deriv φ t,
    ((av.fun_zpow nv).fun_mul (au.comp_of_eq aφ hφ)).fun_mul aφ.deriv,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ nv) (hφ.symm ▸ nu)) dφ
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds,ht.eventually hu] with t he hf
  rw [he,hf,show φ t ^ n = t ^ n * dslope φ 0 t ^ n by rw [factor,mul_zpow]]
  simp only [mul_assoc]

end Schubert.BForm
