module

public import Schubert.BDetBasic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Analytic determinants from pointwise analytic data

The algebraic space of graph velocities needs no chosen norm. One can test
the map on constant vectors and use the normed target for analyticity.
-/

noncomputable section
namespace Schubert.BDet
open Module

section General
variable {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] {z : ℂ}

theorem det_analyticAt_of_eval (f : ℂ → U →ₗ[ℂ] U)
    (h : ∀ (x : U) (l : U →ₗ[ℂ] ℂ), AnalyticAt ℂ (fun s => l (f s x)) z) :
    AnalyticAt ℂ (fun s => LinearMap.det (f s)) z := by
  classical
  let b := finBasis ℂ U
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul ?_
  refine Finset.analyticAt_fun_prod _ fun j _ => ?_
  simp only [LinearMap.toMatrix_apply]
  exact h (b j) (b.coord (σ j))

theorem det_analyticAt_comp {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [FiniteDimensional ℂ Z] (e : Z ≃ₗ[ℂ] U) (f : ℂ → U →ₗ[ℂ] Z)
    (h : ∀ x, AnalyticAt ℂ (fun s => f s x) z) :
    AnalyticAt ℂ (fun s => LinearMap.det (e.toLinearMap.comp (f s))) z := by
  apply det_analyticAt_of_eval
  intro x l
  exact ((l.comp e.toLinearMap).toContinuousLinearMap.analyticAt _).comp (h x)

theorem det_analyticAt {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [FiniteDimensional ℂ Z] (f : ℂ → Z →ₗ[ℂ] Z)
    (h : ∀ x, AnalyticAt ℂ (fun s => f s x) z) :
    AnalyticAt ℂ (fun s => LinearMap.det (f s)) z :=
  det_analyticAt_comp (LinearEquiv.refl ℂ Z) f h

end General

variable {E F V ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [Fintype ι]
    (W : ι → Submodule ℂ V) (i : ι) (v : ℂ → ι → E) (m : ℂ → ∀ j, W j)
    (Q : ℂ → V →ₗ[ℂ] F) (l : ∀ j, W j →ₗ[ℂ] ℂ) (ψ : W i →ₗ[ℂ] W i →ₗ[ℂ] ℂ)
    {z : ℂ} (hv : ∀ j, AnalyticAt ℂ (fun s => v s j) z)
    (hm : AnalyticAt ℂ (fun s => m s i) z) (hQ : ∀ y, AnalyticAt ℂ (fun s => Q s y) z)

include hv hm hQ in
omit [FiniteDimensional ℂ F] in
theorem T_analyticAt (x : D E F W) :
    AnalyticAt ℂ (fun s => T W i (v s) (m s) (Q s) l ψ x) z := by
  simp only [T_apply]
  refine AnalyticAt.prod (AnalyticAt.pi fun j => ?_) (AnalyticAt.prod analyticAt_const ?_)
  · exact ((x.1.toContinuousLinearMap.analyticAt _).comp (hv j)).fun_sub (hQ (x.2 j))
  · exact ((ψ.flip (x.2 i)).toContinuousLinearMap.analyticAt _).comp hm

include hv hm hQ in
theorem det_analyticAt_T (e : R ι F ≃ₗ[ℂ] D E F W) :
    AnalyticAt ℂ (fun s => det W i (v s) (m s) (Q s) l ψ e) z :=
  det_analyticAt_comp e _ (T_analyticAt W i v m Q l ψ hv hm hQ)

end Schubert.BDet
