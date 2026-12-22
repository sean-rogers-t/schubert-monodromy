module

public import Schubert.AnalyticPlaneNormalize

@[expose] public section

/-! # Local sections selecting independent columns for arbitrary rank indices -/

noncomputable section
namespace Schubert.Analytic
open Module Topology Filter

variable {J V W T : Type*} [Fintype J] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [TopologicalSpace T] {n : ℕ}

theorem local_columns_split (J : Type*) [Fintype J]
    (dim : Fintype.card J + n = finrank ℂ V) (P : Module.Grassmannian ℂ V n) :
    ∃ (F : Module.Grassmannian ℂ V n → (J → ℂ) →ₗ[ℂ] V) (R : V →ₗ[ℂ] (J → ℂ)),
      (∀ Q, Function.Injective (F Q)) ∧ (∀ Q, LinearMap.range (F Q) = Q.toSubmodule) ∧
      ∀ᶠ Q in 𝓝 P, R.comp (F Q) = LinearMap.id ∧
        ∀ c, ContinuousAt (fun S => F S c) Q := by
  obtain ⟨R,hR⟩ := Plane.retraction P
  let e : (J → ℂ) ≃ₗ[ℂ] Plane.D V n := LinearEquiv.ofFinrankEq _ _ (by
    unfold Plane.D
    rw [finrank_pi,finrank_pi,Fintype.card_fin,← dim,Nat.add_sub_cancel])
  let F := fun Q => (Plane.pick R Q).toLinearMap.comp e.toLinearMap
  refine ⟨F,e.symm.toLinearMap.comp R.toLinearMap,
    fun Q => (Plane.pick_inj R Q).comp e.injective,fun Q => ?_,?_⟩
  · exact (LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr e.surjective)).trans (Plane.pick_range R Q)
  · filter_upwards [(Plane.good_open R).mem_nhds hR] with Q hQ
    constructor
    · apply LinearMap.ext
      intro c
      change e.symm (R (Plane.pick R Q (e c))) = c
      rw [Plane.pick_left R hQ,e.symm_apply_apply]
    · intro c
      exact (Plane.pick_cont R hQ).clm_apply (continuousAt_const (y:=e c))

theorem local_columns (J : Type*) [Fintype J]
    (dim : Fintype.card J + n = finrank ℂ V) (P : Module.Grassmannian ℂ V n) :
    ∃ F : Module.Grassmannian ℂ V n → (J → ℂ) →ₗ[ℂ] V,
      (∀ Q, Function.Injective (F Q)) ∧ (∀ Q, LinearMap.range (F Q) = Q.toSubmodule) ∧
      ∀ᶠ Q in 𝓝 P, ∀ c, ContinuousAt (fun S => F S c) Q := by
  obtain ⟨F,_,hf,hr,hc⟩ := local_columns_split J dim P
  exact ⟨F,hf,hr,hc.mono fun _ h => h.2⟩

end Schubert.Analytic
