module

public import Schubert.AnalyticPlaneBasic

@[expose] public section

/-! # Continuous families of frames give continuous planes -/

noncomputable section
namespace Schubert.Analytic
open Module Topology Filter

variable {J V W T : Type*} [Fintype J] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [TopologicalSpace T] {n : ℕ}

namespace Plane

theorem continuousAt_map (F : T → (W →L[ℂ] V)) (t : T)
    (hc : ∀ v, ContinuousAt (fun s => F s v) t) : ContinuousAt F t := by
  let b := finBasis ℂ W
  let L : (W →L[ℂ] V) →ₗ[ℂ] (Fin (finrank ℂ W) → V) :=
    { toFun f := fun i => f (b i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective L := fun _ _ h =>
    ContinuousLinearMap.coe_injective (b.ext (fun i => congrFun h i))
  obtain ⟨g,hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have e : (g ∘ (L ∘ F)) = F := funext fun s => DFunLike.congr_fun hg (F s)
  have c : ContinuousAt (L ∘ F) t := continuousAt_pi.mpr fun i => hc (b i)
  rw [← e]
  exact (g.continuous_of_finiteDimensional.continuousAt).comp c

theorem continuous_span : Continuous (span (V:=V) (n:=n)) := continuous_coinduced_rng

end Plane

/-- Continuous evaluations suffice for a continuous family of planes
whenever the frames are injective. The frame domain may be any
finite-dimensional normed complex vector space. -/
theorem continuousAt_grass {P : T → Module.Grassmannian ℂ V n} (F : T → (W →ₗ[ℂ] V))
    (hf : ∀ t, Function.Injective (F t)) (hr : ∀ t, LinearMap.range (F t) = (P t).toSubmodule)
    (t : T) (hc : ∀ v, ContinuousAt (fun s => F s v) t) : ContinuousAt P t := by
  have dim := GrassField.dimension (P t)
  rw [← hr,LinearMap.finrank_range_of_inj (hf t)] at dim
  let e : Plane.D V n ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq _ _ (by
    unfold Plane.D
    rw [finrank_pi,Fintype.card_fin,← dim,Nat.add_sub_cancel])
  let G : T → Plane.Frames V n := fun s =>
    ⟨LinearMap.toContinuousLinearMap ((F s).comp e.toLinearMap),
      (hf s).comp e.injective,by omega⟩
  have eq : Plane.span ∘ G = P := by
    funext s
    apply Module.Grassmannian.ext
    change LinearMap.range ((F s).comp e.toLinearMap) = _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),hr]
  have gc : ContinuousAt G t := tendsto_subtype_rng.mpr
    (Plane.continuousAt_map _ _ (fun v => hc (e v)))
  rw [← eq]
  exact Plane.continuous_span.continuousAt.comp gc

theorem continuousAt_plane_range (dim : Fintype.card J + n = finrank ℂ V)
    (F : T → ((J → ℂ) →ₗ[ℂ] V)) (hf : ∀ t, Function.Injective (F t))
    (t : T) (hc : ∀ v, ContinuousAt (fun s => F s v) t) :
    ContinuousAt (fun s => planeRange dim (F s) (hf s)) t :=
  continuousAt_grass F hf (fun _ => rfl) t hc

end Schubert.Analytic
