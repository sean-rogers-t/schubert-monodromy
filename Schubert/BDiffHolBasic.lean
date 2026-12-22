module

public import Schubert.BFormRepair

@[expose] public section

/-! # Holomorphic differentials in an immersed graph atlas

A coefficient at each centered chart determines a cotangent vector at
that point. To be a holomorphic differential its coefficient function in
each chart must be analytic, including at the center. The spaces for two
graph atlases on the same family of planes are linearly equivalent.
-/

noncomputable section
namespace Schubert.BForm
open Filter Topology BGen

variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace Y] {H : Y → Submodule ℂ V} (A B : ∀ y, Patch E H y)

/-- Holomorphic one-forms, represented by their components at all chart centers. -/
def Hol : Submodule ℂ (Y → ℂ) where
  carrier := {c | ∀ y, AnalyticAt ℂ (coeff (fun z => (A z).e) c y) 0}
  zero_mem' := by
    intro y
    unfold coeff
    simp only [Pi.zero_apply,zero_mul]
    exact analyticAt_const
  add_mem' := by
    intro c c' hc hc' y
    unfold coeff
    simpa only [coeff,Pi.add_apply,add_mul] using (hc y).fun_add (hc' y)
  smul_mem' := by
    intro a c hc y
    unfold coeff
    simpa only [coeff,Pi.smul_apply,smul_eq_mul,mul_assoc] using
      (analyticAt_const (v := a)).fun_mul (hc y)

theorem hol_center_eq {c c' : Y → ℂ} (hc : c ∈ Hol A) (hc' : c' ∈ Hol A)
    (y : Y) (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), c ((A y).e.symm t) = c' ((A y).e.symm t)) :
    c y = c' y := by
  rw [← coeff_zero A c y,← coeff_zero A c' y]
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℂ))
    ((hc y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hc' y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [he] with t ht
  unfold coeff
  rw [ht]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]

theorem rescale_hol {c : Y → ℂ} (hc : c ∈ Hol A) : rescale A B c ∈ Hol B := by
  intro y
  have m : (B y).e.symm 0 ∈ (A y).e.source := by rw [center]; exact (A y).mem
  have a : AnalyticAt ℂ ((A y).e ∘ (B y).e.symm) 0 :=
    (B y).transition (A y) 0 ⟨zero_mem B y,m⟩
  have z : ((A y).e ∘ (B y).e.symm) 0 = 0 := by
    rw [Function.comp_apply,center,(A y).zero]
  exact (((hc y).comp_of_eq a z).fun_mul a.deriv).congr ((change_coeff A B c y).mono fun _ h => h.symm)

theorem rescale_inverse (c : Y → ℂ) : rescale B A (rescale A B c) = c := by
  funext y
  have m : (A y).e.symm 0 ∈ (B y).e.source := by rw [center]; exact (B y).mem
  have h := transition_deriv (A y) (B y) (A y) (zero_mem A y) m
    ((A y).e.map_target (zero_mem A y))
  have e : (A y).e ∘ (A y).e.symm =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [(A y).e.open_target.mem_nhds (zero_mem A y)] with t ht
    exact (A y).e.right_inv ht
  rw [center,(B y).zero,e.deriv_eq,deriv_id] at h
  rw [rescale,rescale,mul_assoc,← h,mul_one]

theorem hol_change : Nonempty (Hol A ≃ₗ[ℂ] Hol B) := by
  refine ⟨{
    toFun := fun c => ⟨rescale A B c.val,rescale_hol A B c.property⟩
    invFun := fun c => ⟨rescale B A c.val,rescale_hol B A c.property⟩
    left_inv := fun c => Subtype.ext (rescale_inverse A B c.val)
    right_inv := fun c => Subtype.ext (rescale_inverse B A c.val)
    map_add' := ?_
    map_smul' := ?_ }⟩
  · intro c c'
    apply Subtype.ext
    funext y
    exact add_mul _ _ _
  · intro a c
    apply Subtype.ext
    funext y
    exact mul_assoc _ _ _

end Schubert.BForm
