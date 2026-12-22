module

public import Schubert.BDetAnalytic
public import Schubert.BDetRegular
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # The order of the augmented determinant on an analytic tangent

At the center the first rows are onto. A fixed linear form detecting the
given tangent completes them to an isomorphism. Comparing this replacement
with the original last row preserves its exact vanishing order.
-/

noncomputable section
namespace Schubert.BDet
open Module Filter
open scoped Topology

/-- A rank-one row correction tested on one vector. No inversion of the
original map is needed. -/
theorem det_adjustment {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (A : U →ₗ[ℂ] U) (z x : U) (f : U →ₗ[ℂ] ℂ) (t : ℂ) (h : A x = t • z) :
    LinearMap.det A * (t + f x) = LinearMap.det (A + f.smulRight z) * t := by
  let b := finBasis ℂ U
  have hv : Global.cramerVec b A (t • z) = t • Global.cramerVec b A z := by
    simp only [Global.cramerVec, map_smul]
  calc
    _ = LinearMap.det A * t + f (LinearMap.det A • x) := by
      rw [map_smul, smul_eq_mul, mul_add]
    _ = _ := by
      rw [← Global.cramerVec_apply b A x, h, hv, map_smul, smul_eq_mul,
        Global.det_add_rankOne b, add_mul, mul_comm t]

variable {E F V ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [Fintype ι]
    (W : ι → Submodule ℂ V)

omit [Fintype ι] [FiniteDimensional ℂ E] in
private theorem detecting_form (x : ℂ → D E F W)
    (hx : ∀ y, AnalyticAt ℂ (fun s => (x s).1 y) 0)
    (hc : ∀ j, AnalyticAt ℂ (fun s => (x s).2 j) 0) (hx0 : x 0 ≠ 0) :
    ∃ f : D E F W →ₗ[ℂ] ℂ, f (x 0) = 1 ∧ AnalyticAt ℂ (fun s => f (x s)) 0 := by
  by_cases he : (x 0).1 = 0
  · have ne : ∃ j, (x 0).2 j ≠ 0 := by
      by_contra! hz
      exact hx0 (Prod.ext he (funext hz))
    obtain ⟨j,hj⟩ := ne
    obtain ⟨p,hp⟩ := Projective.exists_dual_eq_one ℂ hj
    let P : D E F W →ₗ[ℂ] W j := (LinearMap.proj j).comp (LinearMap.snd ℂ _ _)
    exact ⟨p.comp P, hp, (p.toContinuousLinearMap.analyticAt _).comp (hc j)⟩
  have ne : ∃ y, (x 0).1 y ≠ 0 := by
    by_contra! hz
    exact he (LinearMap.ext hz)
  obtain ⟨y,hy⟩ := ne
  obtain ⟨p,hp⟩ := Projective.exists_dual_eq_one ℂ hy
  let P : D E F W →ₗ[ℂ] F := (LinearMap.applyₗ y).comp (LinearMap.fst ℂ _ _)
  exact ⟨p.comp P, hp, (p.toContinuousLinearMap.analyticAt _).comp (hx y)⟩

variable (i : ι) (v : ℂ → ι → E) (m : ℂ → ∀ j, W j) (Q : ℂ → V →ₗ[ℂ] F)
    (l : ∀ j, W j →ₗ[ℂ] ℂ) (ψ : W i →ₗ[ℂ] W i →ₗ[ℂ] ℂ) (e : R ι F ≃ₗ[ℂ] D E F W)

/-- The order is exactly that of the last row on the tangent. -/
theorem det_tangent
    (hv : ∀ j, AnalyticAt ℂ (fun s => v s j) 0)
    (hm : AnalyticAt ℂ (fun s => m s i) 0)
    (hQ : ∀ y, AnalyticAt ℂ (fun s => Q s y) 0)
    (hs : Function.Surjective (T₀ W (v 0) (Q 0) l))
    (x : ℂ → D E F W)
    (hx : ∀ y, AnalyticAt ℂ (fun s => (x s).1 y) 0)
    (hc : ∀ j, AnalyticAt ℂ (fun s => (x s).2 j) 0) (hx0 : x 0 ≠ 0)
    (n : ℕ) (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (he : ∀ᶠ s in 𝓝 (0 : ℂ), T W i (v s) (m s) (Q s) l ψ (x s) = (0,0,s ^ n * u s)) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ a 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), det W i (v s) (m s) (Q s) l ψ e = s ^ n * a s := by
  obtain ⟨p,hp,ap⟩ := detecting_form W x hx hc hx0
  let A := fun s => T W i (v s) (m s) (Q s) l ψ
  let B := fun s => T₀ W (v s) (Q s) l
  let w : R ι F := (0,0,1)
  let q : R ι F →ₗ[ℂ] ℂ := (LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _)
  let f := fun s => p - q.comp (A s)
  let J := fun s => A s + (f s).smulRight w
  have eq (s : ℂ) (y : D E F W) : J s y = ((B s y).1,(B s y).2,p y) := by
    change A s y + (p y - (A s y).2.2) • w = ((A s y).1,(A s y).2.1,p y)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [w]
  have hz : B 0 (x 0) = 0 := by
    exact congrArg (fun y : R ι F => (y.1,y.2.1)) he.self_of_nhds
  have onto : Function.Surjective (J 0) := by
    rintro ⟨a,b,c⟩
    obtain ⟨y,hy⟩ : ∃ y, B 0 y = (a,b) := hs (a,b)
    refine ⟨y + (c - p y) • x 0,?_⟩
    rw [eq, map_add, map_smul, hz, smul_zero, add_zero, hy, map_add, map_smul, hp,
      smul_eq_mul, mul_one, add_sub_cancel]
  let d := fun s => LinearMap.det (e.toLinearMap.comp (J s))
  have nd : d 0 ≠ 0 := by
    intro h
    exact (LinearMap.range_lt_top_of_det_eq_zero h).ne
      (LinearMap.range_eq_top.mpr (e.surjective.comp onto))
  have ad : AnalyticAt ℂ d 0 := by
    apply det_analyticAt_comp
    intro y
    have an := T_analyticAt W i v m Q l ψ hv hm hQ y
    change AnalyticAt ℂ (fun s => A s y) 0 at an
    simp_rw [eq]
    have snd := analyticAt_snd.comp an
    exact (analyticAt_fst.comp an).prod ((analyticAt_fst.comp snd).prod analyticAt_const)
  have ratio (s t : ℂ) (h : A s (x s) = (0,0,t)) :
      det W i (v s) (m s) (Q s) l ψ e * p (x s) = d s * t := by
    have hw : (e.toLinearMap.comp (A s)) (x s) = t • e w := by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h, ← map_smul]
      simp [w]
    have hq : t + f s (x s) = p (x s) := by
      rw [show f s = _ from rfl, LinearMap.sub_apply, LinearMap.comp_apply, h]
      exact add_sub_cancel _ _
    have hJ : e.toLinearMap.comp (J s) =
        e.toLinearMap.comp (A s) + (f s).smulRight (e w) := by
      apply LinearMap.ext
      intro y
      change e (A s y + (f s y) • w) = e (A s y) + (f s y) • e w
      rw [map_add, map_smul]
    change LinearMap.det (e.toLinearMap.comp (A s)) * _ =
      LinearMap.det (e.toLinearMap.comp (J s)) * t
    rw [hJ, ← hq, det_adjustment _ _ _ _ _ hw]
  have np : p (x 0) ≠ 0 := hp ▸ one_ne_zero
  refine ⟨fun s => d s * u s / p (x s), (ad.fun_mul hu).fun_div ap np,
    div_ne_zero (mul_ne_zero nd hu0) np, ?_⟩
  filter_upwards [he, ap.continuousAt.eventually_ne np] with s h ne
  rw [← mul_div_assoc, eq_div_iff ne, ratio s _ h]
  ac_rfl

end Schubert.BDet
