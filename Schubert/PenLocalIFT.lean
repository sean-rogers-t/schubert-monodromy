module

public import Schubert.AnalyticDifferential
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # A local coordinate for a smooth inverse image of a complex line

Adjoin the line parameter and a linear coordinate along the kernel.
The resulting map between spaces of the same dimension has an invertible
derivative. Its analytic local inverse parametrizes the entire germ.
-/

noncomputable section
namespace Schubert.PenLocal
open Filter Module
open scoped Topology ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

def tangent (D : E →L[ℂ] F) (V : F) (L : E →L[ℂ] ℂ) :
    E × ℂ →L[ℂ] F × ℂ :=
  (D.comp (ContinuousLinearMap.fst ℂ E ℂ) -
    (ContinuousLinearMap.snd ℂ E ℂ).smulRight V).prod
    (L.comp (ContinuousLinearMap.fst ℂ E ℂ))

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem complete_tangent (D : E →L[ℂ] F) (V : F) (dim : finrank ℂ E = finrank ℂ F)
    (miss : ∀ w, D w ≠ V) (aug : ∀ u, ∃ (w : E) (s : ℂ), D w = u + s • V) :
    ∃ L : E →L[ℂ] ℂ, Function.Bijective (tangent D V L) := by
  have h : ¬ Function.Injective D := fun hi => by
    obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) dim).mp hi V
    exact miss w hw
  obtain ⟨k,hk,nk⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt (LinearMap.ker_eq_bot (f := D.toLinearMap)).mp h)
  have zero : D k = 0 := hk
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ nk
  let L : E →L[ℂ] ℂ := l.toContinuousLinearMap
  have one : L k = 1 := hl
  have sur : Function.Surjective (tangent D V L) := by
    rintro ⟨u,t⟩
    obtain ⟨w,s,hw⟩ := aug u
    refine ⟨(w + (t - L w) • k,s),Prod.ext ?_ ?_⟩
    · change D (w + (t - L w) • k) - s • V = u
      rw [map_add,map_smul,zero,smul_zero,add_zero,hw,add_sub_cancel_right]
    · change L (w + (t - L w) • k) = t
      rw [map_add,map_smul,one,smul_eq_mul,mul_one,add_sub_cancel]
  have size : finrank ℂ (E × ℂ) = finrank ℂ (F × ℂ) := by
    rw [finrank_prod,finrank_prod,dim]
  exact ⟨L,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (tangent D V L).toLinearMap) size).mpr sur,sur⟩

def slice (g : E → F) (V : F) (L : E →L[ℂ] ℂ) (w : E × ℂ) : F × ℂ :=
  (g w.1 - w.2 • V,L w.1)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem slice_deriv {g : E → F} {D : E →L[ℂ] F} {x : E} (hg : HasFDerivAt g D x)
    (V : F) (L : E →L[ℂ] ℂ) :
    HasFDerivAt (slice g V L) (tangent D V L) (x,0) :=
  ((hg.comp (x,0) hasFDerivAt_fst).sub (hasFDerivAt_snd.smul_const V)).prodMk
    (L.hasFDerivAt.comp (x,0) hasFDerivAt_fst)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem slice_smooth {g : E → F} (hg : ContDiff ℂ ω g) (V : F) (L : E →L[ℂ] ℂ) :
    ContDiff ℂ ω (slice g V L) :=
  ((hg.comp contDiff_fst).sub (contDiff_snd.smul_const V)).prodMk (L.contDiff.comp contDiff_fst)

omit [FiniteDimensional ℂ F] in
theorem local_inverse {g : E → F} {D : E →L[ℂ] F} {x : E} (hg : HasFDerivAt g D x)
    (smooth : ContDiff ℂ ω g) (V : F) (L : E →L[ℂ] ℂ)
    (bij : Function.Bijective (tangent D V L)) :
    ∃ G : F × ℂ → E × ℂ, AnalyticAt ℂ G (g x,L x) ∧
      (∀ᶠ q in 𝓝 (g x,L x), slice g V L (G q) = q) ∧
      (∀ᶠ w in 𝓝 (x,(0 : ℂ)), G (slice g V L w) = w) := by
  have := FiniteDimensional.completeSpace ℂ E
  let A := (LinearEquiv.ofBijective (tangent D V L).toLinearMap bij).toContinuousLinearEquiv
  have hd : HasFDerivAt (slice g V L) (A : E × ℂ →L[ℂ] F × ℂ) (x,0) := slice_deriv hg V L
  have hf := (slice_smooth smooth V L).contDiffAt (x := (x,0))
  have he : slice g V L (x,0) = (g x,L x) := by simp [slice]
  rw [← he]
  refine ⟨hf.localInverse hd (by simp), (hf.to_localInverse hd (by simp)).analyticAt,?_,?_⟩
  · exact (hf.hasStrictFDerivAt hd (by simp)).eventually_right_inverse
  · exact (hf.hasStrictFDerivAt hd (by simp)).eventually_left_inverse

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem stationary {g : E → F} {D : E →L[ℂ] F} {x : E} (hg : HasFDerivAt g D x)
    (V : F) (miss : ∀ w, D w ≠ V) {Z : ℂ → E} {f : ℂ → ℂ}
    (zero : Z 0 = x) (az : AnalyticAt ℂ Z 0) (af : AnalyticAt ℂ f 0)
    (eq : ∀ᶠ s in 𝓝 0, g (Z s) = g x + f s • V) : deriv f 0 = 0 := by
  have h := hg.comp_hasDerivAt_of_eq 0 az.differentiableAt.hasDerivAt zero.symm
  have e : D (deriv Z 0) = deriv f 0 • V :=
    h.unique (((af.differentiableAt.hasDerivAt.smul_const V).const_add (g x)).congr_of_eventuallyEq eq)
  by_contra ne
  apply miss ((deriv f 0)⁻¹ • deriv Z 0)
  rw [map_smul,e,inv_smul_smul₀ ne]

/-- The linear coordinate parametrizes the whole germ of the incidence
equation. The derivative of its projection to the line is zero. -/
theorem local_curve {g : E → F} {D : E →L[ℂ] F} {x : E} (hg : HasFDerivAt g D x)
    (smooth : ContDiff ℂ ω g) (V : F) (dim : finrank ℂ E = finrank ℂ F)
    (miss : ∀ w, D w ≠ V) (aug : ∀ u, ∃ (w : E) (s : ℂ), D w = u + s • V) :
    ∃ (Z : ℂ → E) (f : ℂ → ℂ) (L : E →L[ℂ] ℂ),
      Z 0 = x ∧ f 0 = 0 ∧ AnalyticAt ℂ Z 0 ∧ AnalyticAt ℂ f 0 ∧ deriv f 0 = 0 ∧
      (∀ᶠ s in 𝓝 0, g (Z s) = g x + f s • V ∧ L (Z s) - L x = s) ∧
      (∀ᶠ w in 𝓝 (x,(0 : ℂ)), g w.1 = g x + w.2 • V →
        (Z (L w.1 - L x),f (L w.1 - L x)) = w) := by
  obtain ⟨L,bij⟩ := complete_tangent D V dim miss aug
  obtain ⟨G,ag,right,left⟩ := local_inverse hg smooth V L bij
  let b : ℂ → F × ℂ := fun s => (g x,L x + s)
  have ab : AnalyticAt ℂ b 0 := analyticAt_const.prod (analyticAt_const.add analyticAt_id)
  have bz : b 0 = (g x,L x) := by simp [b]
  have at0 : G (b 0) = (x,0) := by
    rw [show b 0 = slice g V L (x,0) from by simp [b,slice]]
    exact left.self_of_nhds
  let Z : ℂ → E := fun s => (G (b s)).1
  let f : ℂ → ℂ := fun s => (G (b s)).2
  have az : AnalyticAt ℂ Z 0 := analyticAt_fst.comp (ag.comp_of_eq ab bz)
  have af : AnalyticAt ℂ f 0 := analyticAt_snd.comp (ag.comp_of_eq ab bz)
  have eq : ∀ᶠ s in 𝓝 0, g (Z s) = g x + f s • V ∧ L (Z s) - L x = s := by
    have tb : Tendsto b (𝓝 0) (𝓝 (g x,L x)) := bz ▸ ab.continuousAt
    filter_upwards [tb.eventually right] with s hs
    have h₁ : g (Z s) - f s • V = g x := congrArg Prod.fst hs
    have h₂ : L (Z s) = L x + s := congrArg Prod.snd hs
    exact ⟨sub_eq_iff_eq_add.mp h₁, by rw [h₂,add_sub_cancel_left]⟩
  have zero : Z 0 = x := congrArg Prod.fst at0
  refine ⟨Z,f,L,zero,congrArg Prod.snd at0,az,af,stationary hg V miss zero az af
    (eq.mono fun _ h => h.1),eq,?_⟩
  filter_upwards [left] with w hw h
  have eb : b (L w.1 - L x) = slice g V L w := by
    simp [b,slice,h]
  change G (b (L w.1 - L x)) = w
  rw [eb,hw]

end Schubert.PenLocal
