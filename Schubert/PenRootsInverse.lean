module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section
namespace Schubert.Analytic.PenRoots
open Polynomial
open scoped Topology

variable {I : Type} [Fintype I]

/-!
# Local continuation of a simple root

For a polynomial with polynomial coefficients in the parameters, augment
the evaluation map by the parameter coordinates. Its derivative at a simple
root is invertible because a vector in its kernel must be vertical and the
vertical derivative is the usual polynomial derivative.
-/

theorem smooth (p : MvPolynomial I ℚ) :
    ContDiff ℂ 1 (fun x : I → ℂ => MvPolynomial.aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (contDiff_apply ℂ (fun _ : I => ℂ) i)

variable (q : Polynomial (MvPolynomial I ℚ))

omit [Fintype I] in
def fiber (x : I → ℂ) : ℂ[X] := q.map (MvPolynomial.aeval x).toRingHom

private def augmented (u : (I → ℂ) × ℂ) : (I → ℂ) × ℂ :=
  (u.1, (fiber q u.1).eval u.2)

private theorem smooth_augmented : ContDiff ℂ 1 (augmented q) := by
  refine contDiff_fst.prodMk (g := fun u : (I → ℂ) × ℂ => (fiber q u.1).eval u.2) ?_
  simp only [fiber, eval_map]
  induction q using Polynomial.induction_on' with
  | add p r hp hr => simp only [eval₂_add]; exact hp.add hr
  | monomial n a =>
    simp only [eval₂_monomial, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact ((smooth a).comp contDiff_fst).mul (contDiff_snd.pow n)

private theorem regular (x : I → ℂ) (z : ℂ) (hd : (fiber q x).derivative.eval z ≠ 0) :
    Function.Injective (fderiv ℂ (augmented q) (x, z)) := by
  let D := fderiv ℂ (augmented q) (x, z)
  have H : HasFDerivAt (augmented q) D (x, z) :=
    ((smooth_augmented q).differentiable one_ne_zero (x, z)).hasFDerivAt
  have H₁ (v : (I → ℂ) × ℂ) : (D v).1 = v.1 :=
    DFunLike.congr_fun (H.fst.unique hasFDerivAt_fst) v
  have H₂ : D (0, 1) = (0, (fiber q x).derivative.eval z) :=
    (H.comp_hasDerivAt z ((hasDerivAt_const z x).prodMk (hasDerivAt_id' z))).unique
      ((hasDerivAt_const z x).prodMk ((fiber q x).hasDerivAt z))
  apply (injective_iff_map_eq_zero D).mpr
  rintro ⟨u, t⟩ h
  have hu : u = 0 := (H₁ (u, t)).symm.trans (congrArg Prod.fst h)
  subst u
  rw [show ((0 : I → ℂ), t) = t • ((0 : I → ℂ), (1 : ℂ)) by simp, map_smul, H₂] at h
  have ht : t * (fiber q x).derivative.eval z = 0 := congrArg Prod.snd h
  exact Prod.ext rfl ((mul_eq_zero.mp ht).resolve_right hd)

private theorem invert (x : I → ℂ) (z : ℂ) (hd : (fiber q x).derivative.eval z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ((I → ℂ) × ℂ) ((I → ℂ) × ℂ),
      (x, z) ∈ e.source ∧ augmented q = ⇑e := by
  let D := (fderiv ℂ (augmented q) (x, z)).toLinearMap
  have hinj : Function.Injective D := regular q x z hd
  let L := LinearEquiv.ofBijective D ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let W := L.toContinuousLinearEquiv
  have hf := (smooth_augmented q).contDiffAt (x := (x, z))
  have hd' : HasFDerivAt (augmented q) (W : ((I → ℂ) × ℂ) →L[ℂ] (I → ℂ) × ℂ) (x, z) :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨hf.toOpenPartialHomeomorph _ hd' one_ne_zero,
    hf.mem_toOpenPartialHomeomorph_source hd' one_ne_zero, rfl⟩

/-- A branch through a simple root is continuous throughout some neighborhood. -/
theorem branch (x : I → ℂ) (z : ℂ) (hs : (fiber q x).Separable)
    (hz : (fiber q x).eval z = 0) :
    ∃ r : (I → ℂ) → ℂ, r x = z ∧
      ∀ᶠ y in 𝓝 x, ContinuousAt r y ∧ (fiber q y).eval (r y) = 0 := by
  have hd : (fiber q x).derivative.eval z ≠ 0 := by
    rw [← eval₂_id]
    exact hs.eval₂_derivative_ne_zero _ (by rw [eval₂_id]; exact hz)
  obtain ⟨e, h, he⟩ := invert q x z hd
  have hx : e (x, z) = (x, 0) := by rw [← he, augmented, hz]
  let g : (I → ℂ) → (I → ℂ) × ℂ := fun y => (y, 0)
  have cg : Continuous g := continuous_id.prodMk continuous_const
  refine ⟨fun y => (e.symm (g y)).2, ?_, ?_⟩
  · change (e.symm (x, 0)).2 = z
    rw [← hx, e.left_inv h]
  have hx' : g x ∈ e.target := by
    change (x, 0) ∈ e.target
    rw [← hx]
    exact e.map_source h
  filter_upwards [cg.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hx')] with y hy
  have H := e.right_inv (show g y ∈ e.target from hy)
  rw [← he] at H
  have H₁ : (e.symm (g y)).1 = y := congrArg Prod.fst H
  have H₂ : (fiber q (e.symm (g y)).1).eval (e.symm (g y)).2 = 0 := congrArg Prod.snd H
  rw [H₁] at H₂
  exact ⟨((e.continuousAt_symm hy).comp cg.continuousAt).snd, H₂⟩

end Schubert.Analytic.PenRoots

