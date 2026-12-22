module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Moving a finite subset of the affine plane onto the real axis

A horizontal shear makes the real coordinates distinct. A vertical
shear then subtracts the polynomial interpolating the heights. Both
shears together extend to a homeomorphism fixing infinity.
-/

noncomputable section
namespace Schubert.BVal

open OnePoint
open scoped Classical

private theorem distinct_projection (S : Set ℂ) (hS : S.Finite) :
    ∃ a : ℝ, Set.InjOn (fun z : ℂ => z.re + a*z.im) S := by
  obtain ⟨a,ha⟩ := ((hS.prod hS).image
    (fun p : ℂ × ℂ => (p.1.re - p.2.re) / (p.2.im - p.1.im))).exists_notMem
  refine ⟨a,?_⟩
  intro z hz w hw eq
  change z.re + a*z.im = w.re + a*w.im at eq
  by_cases e : w.im = z.im
  · rw [e] at eq
    exact Complex.ext (add_right_cancel eq) e.symm
  apply (ha ⟨(z,w),⟨hz,hw⟩,?_⟩).elim
  exact (div_eq_iff (sub_ne_zero.mpr e)).mpr (by linarith)

private theorem interpolate (S : Set ℂ) (hS : S.Finite) (r : ℂ → ℝ) (hr : Set.InjOn r S) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ z ∈ S, f (r z) = z.im := by
  let L (w : ℂ) (t : ℝ) :=
    ∏ v ∈ hS.toFinset.erase w, (t - r v) / (r w - r v)
  let f (t : ℝ) := ∑ w ∈ hS.toFinset, w.im * L w t
  refine ⟨f,?_,?_⟩
  · refine continuous_finsetSum _ fun w _ => continuous_const.mul ?_
    exact continuous_finsetProd _ fun v _ => (continuous_id.sub continuous_const).div_const _
  intro z hz
  have mem := hS.mem_toFinset.mpr hz
  unfold f
  rw [Finset.sum_eq_single_of_mem z mem]
  · have one : L z (r z) = 1 := by
      apply Finset.prod_eq_one
      intro w hw
      obtain ⟨ne,hit⟩ := Finset.mem_erase.mp hw
      exact div_self (sub_ne_zero.mpr (fun e => ne (hr hz (hS.mem_toFinset.mp hit) e).symm))
    rw [one,mul_one]
  · intro w _ ne
    have zero : L w (r z) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne.symm,mem⟩) (by simp)
    rw [zero,mul_zero]

private def horizontal (a : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1 + a*p.2,p.2)
  invFun p := (p.1 - a*p.2,p.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  continuous_toFun := (continuous_fst.add (continuous_const.mul continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (continuous_const.mul continuous_snd)).prodMk continuous_snd

private def vertical (f : ℝ → ℝ) (hf : Continuous f) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1,p.2 - f p.1)
  invFun p := (p.1,p.2 + f p.1)
  left_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hf.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hf.comp continuous_fst))

theorem straighten_affine (S : Set ℂ) (hS : S.Finite) :
    ∃ g : ℂ ≃ₜ ℂ, ∀ z ∈ S, (g z).im = 0 := by
  obtain ⟨a,ha⟩ := distinct_projection S hS
  obtain ⟨f,hf,eq⟩ := interpolate S hS _ ha
  let e := Complex.equivRealProdCLM.toHomeomorph
  exact ⟨((e.trans (horizontal a)).trans (vertical f hf)).trans e.symm,
    fun z hz => sub_eq_zero.mpr (eq z hz).symm⟩

/-- Reparametrize a topological sphere so all finite exceptional points
lie on the common equator. Any chosen point at infinity stays fixed. -/
theorem straighten {X : Type*} [TopologicalSpace X] (D : Set X) (hD : D.Finite)
    (e₀ : OnePoint ℂ ≃ₜ X) :
    ∃ e : OnePoint ℂ ≃ₜ X, e ∞ = e₀ ∞ ∧ ∀ z : ℂ, e z ∈ D → z.im = 0 := by
  let j : ℂ → X := fun z => e₀ z
  have inj : Function.Injective j := e₀.injective.comp OnePoint.coe_injective
  obtain ⟨g,hg⟩ := straighten_affine (j ⁻¹' D) (hD.preimage inj.injOn)
  refine ⟨g.symm.onePointCongr.trans e₀,rfl,fun z hz => ?_⟩
  simpa only [g.apply_symm_apply] using hg (g.symm z) hz

end Schubert.BVal

