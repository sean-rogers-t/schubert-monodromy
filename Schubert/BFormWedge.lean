module

public import Schubert.BValBalance
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # The differential of a normalized moving line

The derivative of the scalar normalizing factor is parallel to the mark
and disappears under the alternating pairing. A zero of the denominator
therefore contributes twice its order to the polar part.
-/

noncomputable section
namespace Schubert.BForm
open Topology Filter BVal
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

theorem normalized (ψ : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (alt : ∀ w, ψ w w = 0)
    (l : W →ₗ[ℂ] ℂ) {w : ℂ → W} {s : ℂ} (hw : AnalyticAt ℂ w s) (hl : l (w s) ≠ 0) :
    ψ ((l (w s))⁻¹ • w s) (deriv (fun z => (l (w z))⁻¹ • w z) s) =
      ψ (w s) (deriv w s) / l (w s)^2 := by
  have al : AnalyticAt ℂ (fun z => l (w z)) s :=
    (l.toContinuousLinearMap.analyticAt _).comp hw
  have d := (al.fun_inv hl).differentiableAt.hasDerivAt.fun_smul hw.differentiableAt.hasDerivAt
  rw [d.deriv,map_smul,LinearMap.smul_apply,map_add,map_smul,map_smul,alt]
  simp only [smul_eq_mul,mul_zero,add_zero,div_eq_mul_inv,← inv_pow]
  ring

omit [FiniteDimensional ℂ W] in
theorem normalized_order (ψ : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (l : W →ₗ[ℂ] ℂ)
    {w : ℂ → W} {r q : ℕ} (hr : UnitOrder (fun t => ψ (w t) (deriv w t)) r)
    (hq : UnitOrder (fun t => l (w t)) q) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      l (w t) ≠ 0 ∧ ψ (w t) (deriv w t) / l (w t)^2 = t ^ ((r : ℤ) - 2*q) * u t := by
  obtain ⟨u,au,nu,hu⟩ := hr.div (hq.pow 2)
  obtain ⟨v,av,nv,hv⟩ := hq
  refine ⟨u,au,nu,?_⟩
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds,hv.filter_mono nhdsWithin_le_nhds,
    (av.continuousAt.eventually_ne nv).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t he hf hn ht
  have nt : t ≠ 0 := ht
  refine ⟨hf.symm ▸ mul_ne_zero (pow_ne_zero _ nt) hn,?_⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_comm (q : ℤ)] using he (.inl nt)

end Schubert.BForm
