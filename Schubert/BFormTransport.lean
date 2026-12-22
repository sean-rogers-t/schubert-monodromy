module

public import Schubert.BGenAtlas


@[expose] public section

/-! # The alternating derivative as a one-form in the graph atlas -/

noncomputable section
namespace Schubert.BForm
open Filter Topology Module BGen
open scoped Classical

variable {E V W Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [TopologicalSpace Y]
    {H : Y → Submodule ℂ V} (A : ∀ y, Patch E H y)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem zero_mem (y : Y) : (0 : ℂ) ∈ (A y).e.target := by
  rw [← (A y).zero]
  exact (A y).e.map_source (A y).mem

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem center (y : Y) : (A y).e.symm 0 = y := by
  rw [← (A y).zero]
  exact (A y).e.left_inv (A y).mem

/-- The coefficient relative to the preferred centered parameter. -/
def angular (ψ : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (N : Y → W) (y : Y) : ℂ :=
  ψ (N y) (deriv (N ∘ (A y).e.symm) 0)

/-- The derivative of a vector-valued function in two local parameters.
Differentiability in just one of the two charts suffices. -/
theorem transport (N : Y → W) (y : Y) (t : ℂ) (ht : t ∈ (A y).e.target)
    (hN : DifferentiableAt ℂ (N ∘ (A y).e.symm) t) :
    let z := (A y).e.symm t
    deriv (N ∘ (A y).e.symm) t =
      deriv ((A z).e ∘ (A y).e.symm) t • deriv (N ∘ (A z).e.symm) 0 := by
  intro z
  let a := (A y).e
  let b := (A z).e
  have h0 : b (a.symm t) = 0 := (A z).zero
  have ht' : z ∈ a.source := a.map_target ht
  have hu : t ∈ (a.symm.trans b).source := ⟨ht,(A z).mem⟩
  have hv : 0 ∈ (b.symm.trans a).source := ⟨zero_mem A z,by
    change b.symm 0 ∈ a.source
    rw [show b.symm 0 = z from center A z]
    exact ht'⟩
  have ta : AnalyticAt ℂ (b ∘ a.symm) t := (A y).transition (A z) t hu
  have tb : AnalyticAt ℂ (a ∘ b.symm) 0 := (A z).transition (A y) 0 hv
  have eq : (a ∘ b.symm) 0 = t := by
    simp only [Function.comp_apply,show b.symm 0 = z from center A z]
    exact a.right_inv ht
  have nb : DifferentiableAt ℂ (N ∘ b.symm) 0 := by
    have d := (show DifferentiableAt ℂ (N ∘ a.symm) ((a ∘ b.symm) 0) from eq.symm ▸ hN).comp
      0 tb.differentiableAt
    apply d.congr_of_eventuallyEq
    filter_upwards [(b.symm.trans a).open_source.mem_nhds hv] with u hu
    exact congrArg N (a.left_inv hu.2).symm
  have e : N ∘ a.symm =ᶠ[𝓝 t] (N ∘ b.symm) ∘ (b ∘ a.symm) := by
    filter_upwards [(a.symm.trans b).open_source.mem_nhds hu] with u h
    exact congrArg N (b.left_inv h.2).symm
  have hb : DifferentiableAt ℂ (N ∘ b.symm) ((b ∘ a.symm) t) := by
    rw [Function.comp_apply,h0]; exact nb
  have d := deriv.scomp t hb ta.differentiableAt
  rw [show (b ∘ a.symm) t = 0 from h0] at d
  exact e.deriv_eq.trans d

theorem angular_change (ψ : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (N : Y → W)
    (y : Y) (t : ℂ) (ht : t ∈ (A y).e.target)
    (hN : DifferentiableAt ℂ (N ∘ (A y).e.symm) t) :
    let z := (A y).e.symm t
    angular A ψ N z * deriv ((A z).e ∘ (A y).e.symm) t =
      ψ (N z) (deriv (N ∘ (A y).e.symm) t) := by
  intro z
  rw [transport A N y t ht hN,map_smul,smul_eq_mul,mul_comm]
  rfl

end Schubert.BForm
