module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Continuation of a rigid solution to a square system

Adjoin the parameters to the output of the equations. Every vector in
the derivative kernel then has zero parameter component, so it suffices
to compute the derivative along lines with the parameters fixed.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart

open Module
open scoped Topology

variable {A E B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]

theorem line_deriv (u v : A) :
    HasDerivAt (fun t : ℂ => u + t • v) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add u)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [CompleteSpace E] [CompleteSpace A]
    {G : E × A → B} {x : E} {u : A} {D : A → B} {b : B}

private def joined (G : E × A → B) (z : E × A) := (z.1,G z)

private theorem invert_joined (sq : finrank ℂ A = finrank ℂ B) (smooth : ContDiff ℂ 1 G)
    (along : ∀ v, HasDerivAt (fun t : ℂ => G (x,u + t • v)) (D v) 0)
    (rigid : ∀ v, D v = 0 → v = 0) :
    ∃ e : OpenPartialHomeomorph (E × A) (E × B), (x,u) ∈ e.source ∧ joined G = ⇑e := by
  have hf : ContDiffAt ℂ 1 (joined G) (x,u) := (contDiff_fst.prodMk smooth).contDiffAt
  let T := fderiv ℂ (joined G) (x,u)
  have hT : HasFDerivAt (joined G) T (x,u) := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    rintro ⟨w,v⟩ eq
    have hw : w = 0 :=
      (DFunLike.congr_fun (hT.fst.unique hasFDerivAt_fst) (w,v)).symm.trans (congrArg Prod.fst eq)
    subst w
    have h := hT.snd.comp_hasDerivAt_of_eq (0 : ℂ)
      ((hasDerivAt_const (0 : ℂ) x).prodMk (line_deriv u v)) (by simp)
    have hv : (T (0,v)).2 = D v := h.unique (along v)
    exact Prod.ext rfl (rigid v (hv.symm.trans (congrArg Prod.snd eq)))
  have dim : finrank ℂ (E × A) = finrank ℂ (E × B) := by rw [finrank_prod,finrank_prod,sq]
  let W := (LinearEquiv.ofBijective T.toLinearMap ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩).toContinuousLinearEquiv
  have hW : HasFDerivAt (joined G) (W : (E × A) →L[ℂ] (E × B)) (x,u) := hT
  exact ⟨hf.toOpenPartialHomeomorph _ hW one_ne_zero,
    hf.mem_toOpenPartialHomeomorph_source hW one_ne_zero,rfl⟩

/-- Locally the solutions form the graph of a continuous branch. -/
theorem inverse_branch (sq : finrank ℂ A = finrank ℂ B) (smooth : ContDiff ℂ 1 G)
    (along : ∀ v, HasDerivAt (fun t : ℂ => G (x,u + t • v)) (D v) 0)
    (rigid : ∀ v, D v = 0 → v = 0) (base : G (x,u) = b) :
    ∃ f : E → A, f x = u ∧ ContinuousAt f x ∧
      (∀ᶠ y in 𝓝 x, G (y,f y) = b) ∧ ∀ᶠ z in 𝓝 (x,u), G z = b → z.2 = f z.1 := by
  obtain ⟨e,h,he⟩ := invert_joined sq smooth along rigid
  let g := fun y : E => (y,b)
  have cg : Continuous g := continuous_id.prodMk continuous_const
  have hx : e (x,u) = g x := by rw [← he,joined,base]
  have ht : g x ∈ e.target := hx ▸ e.map_source h
  refine ⟨fun y => (e.symm (g y)).2,?_,((e.continuousAt_symm ht).comp cg.continuousAt).snd,?_,?_⟩
  · change (e.symm (g x)).2 = u
    rw [← hx,e.left_inv h]
  · filter_upwards [cg.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht)] with y hy
    have a := e.right_inv (show g y ∈ e.target from hy)
    rw [← he] at a
    have a₁ : (e.symm (g y)).1 = y := congrArg Prod.fst a
    have a₂ : G ((e.symm (g y)).1,(e.symm (g y)).2) = b := congrArg Prod.snd a
    rwa [a₁] at a₂
  filter_upwards [e.open_source.mem_nhds h] with z hz eq
  have h' : e z = g z.1 := by rw [← he,joined,eq]
  rw [← h',e.left_inv hz]

end ThreePlane.Compute.LR.Chart
