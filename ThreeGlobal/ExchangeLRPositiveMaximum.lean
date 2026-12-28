module

public import ThreeGlobal.ExchangeLRBranchInverse
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.LinearAlgebra.Projection

/-!
# A maximum in an affine chart forces a square system

For a submersion, the derivative kernel supplies local coordinates on
the fiber. If a complex-linear observation separates the maximizing
point from the rest of that fiber, the maximum modulus principle forces
the kernel to vanish.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Positive

open Module Filter
open scoped Topology

variable {E B G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [StrictConvexSpace ℝ G]

private theorem trivial_parameter {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    {g : K → E} {a : K} {x : E} (obs : E →L[ℂ] G) (φ : E → K)
    (at_a : g a = x) (smooth : ContDiffAt ℂ 1 g a)
    (lift : ∀ᶠ y in 𝓝 a, φ (g y) = y ∧ ‖obs (g y)‖ ≤ ‖obs x‖ ∧
      (obs (g y) = obs x → g y = x)) (v : K) : v = 0 := by
  have h : ∀ᶠ y in 𝓝 a, DifferentiableAt ℂ (obs ∘ g) y := by
    filter_upwards [smooth.eventually (by simp)] with y hy
    exact obs.differentiableAt.comp y (hy.differentiableAt one_ne_zero)
  have extremal : IsLocalMax (norm ∘ (obs ∘ g)) a := by
    filter_upwards [lift] with y hy
    simpa only [Function.comp_apply,at_a] using hy.2.1
  have same := Complex.eventually_eq_of_isLocalMax_norm h extremal
  have eq : id =ᶠ[𝓝 a] (fun _ => φ x) := by
    filter_upwards [same,lift] with y e hy
    have hg := hy.2.2 (by simpa only [Function.comp_apply,at_a] using e)
    exact hy.1.symm.trans (congrArg φ hg)
  have d := (hasFDerivAt_id (𝕜 := ℂ) a).unique
    ((hasFDerivAt_const (𝕜 := ℂ) (φ x) a).congr_of_eventuallyEq eq)
  exact DFunLike.congr_fun d v

variable [FiniteDimensional ℂ E] [CompleteSpace E]

theorem square_at_maximum {f : E → B} {x : E} {D : E →L[ℂ] B}
    (hf : ContDiffAt ℂ 1 f x) (hd : HasFDerivAt f D x) (onto : Function.Surjective D)
    (obs : E →L[ℂ] G) (max : ∀ y, f y = f x → ‖obs y‖ ≤ ‖obs x‖)
    (sep : ∀ y, f y = f x → obs y = obs x → y = x) :
    finrank ℂ E = finrank ℂ B := by
  let K := LinearMap.ker D.toLinearMap
  obtain ⟨L,hL⟩ := K.exists_isCompl
  let π := (K.projectionOnto L hL).toContinuousLinearMap
  let T := D.prod π
  have proj (v : K) : π v = v := Submodule.projectionOnto_apply_left hL v
  have bij : Function.Bijective T := by
    constructor
    · apply (injective_iff_map_eq_zero T).mpr
      intro u h
      let v : K := ⟨u,congrArg Prod.fst h⟩
      have e : v = 0 := (proj v).symm.trans (congrArg Prod.snd h)
      exact congrArg Subtype.val e
    rintro ⟨b,v⟩
    obtain ⟨u,hu⟩ := onto b
    let z : K := v - π u
    refine ⟨u + z, Prod.ext ?_ ?_⟩
    · change D (u + ↑z) = b
      rw [map_add,hu,show D z = 0 from z.property,add_zero]
    change π (u + ↑z) = v
    rw [map_add,proj]
    exact add_sub_cancel _ _
  let A := (LinearEquiv.ofBijective T.toLinearMap bij).toContinuousLinearEquiv
  let q := fun u => (f u,π u)
  have hq : ContDiffAt ℂ 1 q x := hf.prodMk π.contDiff.contDiffAt
  have dq : HasFDerivAt q (A : E →L[ℂ] B × K) x := hd.prodMk π.hasFDerivAt
  let e := hq.toOpenPartialHomeomorph q dq one_ne_zero
  let j : K → B × K := fun y => (f x,y)
  let g : K → E := e.symm ∘ j
  have hx : q x ∈ e.target := hq.image_mem_toOpenPartialHomeomorph_target dq one_ne_zero
  have gx : g (π x) = x := hq.localInverse_apply_image dq one_ne_zero
  have cj : ContDiff ℂ 1 j := contDiff_const.prodMk contDiff_id
  have cg : ContDiffAt ℂ 1 g (π x) :=
    (hq.to_localInverse dq one_ne_zero).comp (π x) cj.contDiffAt
  have lift : ∀ᶠ y in 𝓝 (π x), π (g y) = y ∧ ‖obs (g y)‖ ≤ ‖obs x‖ ∧
      (obs (g y) = obs x → g y = x) := by
    filter_upwards [cj.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (show j (π x) ∈ e.target from hx))] with y hy
    have h : q (g y) = j y := e.right_inv hy
    have eq : f (g y) = f x := congrArg Prod.fst h
    exact ⟨congrArg Prod.snd h,max _ eq,sep _ eq⟩
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    exact congrArg Subtype.val (trivial_parameter obs π gx cg lift (⟨v,hv⟩ : K))
  exact (LinearEquiv.ofBijective D.toLinearMap ⟨inj,onto⟩).finrank_eq

end ThreePlane.Compute.LR.Positive
