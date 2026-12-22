module

public import Schubert.AnalyticSpectral
public import Schubert.AnalyticPlaneNormalize

@[expose] public section

/-!
# Residual equations with a fixed complement

In a normalized Grassmannian chart the operator x ↦ x − F(P) R x
projects onto the fixed kernel of R along the plane P. It is the
identity on that kernel. For any continuous family in this chart
the operator on sections is therefore a split surjection over C(T,ℂ).
-/

noncomputable section
namespace Schubert.Analytic.Plane
open Module

variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [TopologicalSpace T] {n : ℕ}
    (R : V →L[ℂ] D V n)

theorem ker_dim {P : Module.Grassmannian ℂ V n} (h : Good R P) :
    finrank ℂ (LinearMap.ker R.toLinearMap) = n := by
  have sur : Function.Surjective R.toLinearMap := fun c => ⟨_,pick_left R h c⟩
  have dim := R.toLinearMap.finrank_range_add_finrank_ker
  have d : finrank ℂ (D V n) = finrank ℂ V - n := by
    unfold D
    rw [finrank_pi,Fintype.card_fin]
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,d] at dim
  have := GrassField.dimension P
  omega

def residual {P : Module.Grassmannian ℂ V n} (h : Good R P) :
    V →ₗ[ℂ] LinearMap.ker R.toLinearMap :=
  LinearMap.codRestrict _ ((LinearMap.id : V →ₗ[ℂ] V) -
    (pick R P).toLinearMap.comp R.toLinearMap) (fun x => by
    change R (x - pick R P (R x)) = 0
    rw [map_sub,pick_left R h,sub_self])

theorem residual_zero {P : Module.Grassmannian ℂ V n} (h : Good R P)
    (x : V) (hx : residual R h x = 0) : x ∈ P.toSubmodule := by
  have he : x - pick R P (R x) = 0 := congrArg Subtype.val hx
  exact (sub_eq_zero.mp he).symm ▸ pick_mem R P (R x)

theorem residual_fix {P : Module.Grassmannian ℂ V n} (h : Good R P)
    (x : LinearMap.ker R.toLinearMap) : residual R h x.val = x := by
  apply Subtype.ext
  change x.val - pick R P (R x.val) = x.val
  rw [show R x.val = 0 from x.property,map_zero,sub_zero]

variable {P : T → Module.Grassmannian ℂ V n} (c : Continuous P)
    (h : ∀ t, Good R (P t)) (e : LinearMap.ker R.toLinearMap ≃ₗ[ℂ] (Fin n → ℂ))

include c in
theorem residual_continuous (x : C(T,V)) : Continuous (fun t => residual R (h t) (x t)) := by
  have cp : Continuous (fun t => pick R (P t)) :=
    continuous_iff_continuousAt.mpr fun t => (pick_cont R (h t)).comp c.continuousAt
  exact (x.continuous.sub (cp.clm_apply (R.continuous.comp x.continuous))).subtype_mk _

def equations (c : Continuous P) : C(T,V) →ₗ[C(T,ℂ)] (Fin n → C(T,ℂ)) where
  toFun x i := ⟨fun t => e (residual R (h t) (x t)) i, (continuous_apply i).comp
    (e.continuous_of_finiteDimensional.comp (residual_continuous R c h x))⟩
  map_add' x y := by
    funext i
    apply ContinuousMap.ext
    intro t
    change e (residual R (h t) (x t + y t)) i =
      e (residual R (h t) (x t)) i + e (residual R (h t) (y t)) i
    rw [map_add,map_add,Pi.add_apply]
  map_smul' r x := by
    funext i
    apply ContinuousMap.ext
    intro t
    change e (residual R (h t) (r t • x t)) i = r t • e (residual R (h t) (x t)) i
    rw [map_smul,map_smul,Pi.smul_apply]

theorem equations_surjective : Function.Surjective (equations R h e c) := by
  intro u
  let x := fun t => e.symm (fun i => u i t)
  have cx : Continuous x := e.symm.continuous_of_finiteDimensional.comp
    (continuous_pi fun i => (u i).continuous)
  refine ⟨⟨fun t => (x t).val,continuous_subtypeVal.comp cx⟩,funext fun i => ?_⟩
  apply ContinuousMap.ext
  intro t
  change e (residual R (h t) (x t).val) i = u i t
  rw [residual_fix]
  exact congrFun (e.apply_symm_apply _) i

theorem equations_mem (x : C(T,V)) (hx : equations R h e c x = 0) (t : T) :
    x t ∈ (P t).toSubmodule := by
  apply residual_zero R (h t)
  apply e.injective
  rw [map_zero]
  exact funext fun i => DFunLike.congr_fun (congrFun hx i) t

end Schubert.Analytic.Plane
