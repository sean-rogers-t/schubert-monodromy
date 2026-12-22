module

public import Schubert.BHolDiscRegular
public import Schubert.BHolDiscLabels
public import Schubert.BHolEven

@[expose] public section

/-! # A simple discriminant zero over the double sheet

Subtract the positive row from the negative one and divide out the local
parameter s. The new row limits to minus twice the first jet. Jet
independence makes the new determinant a unit. Its square therefore gives
an order-one zero in the base displacement s².
-/

noncomputable section
namespace Schubert.BHol
open Filter Topology Set
open scoped Classical OnePoint

/-- The analytic continuation of (g(-s) - g(s)) / s. -/
def diffRow (g : ℂ → ℂ) (s : ℂ) := -(dslope g 0 (-s)) - dslope g 0 s

theorem diffRow_factor (g : ℂ → ℂ) (s : ℂ) : g (-s) = g s + s * diffRow g s := by
  have hp := sub_smul_dslope g 0 s
  have hm := sub_smul_dslope g 0 (-s)
  simp only [sub_zero,smul_eq_mul] at hp hm
  unfold diffRow
  linear_combination hm.symm - hp.symm

theorem diffRow_zero (g : ℂ → ℂ) : diffRow g 0 = -2 * deriv g 0 := by
  simp only [diffRow,neg_zero,dslope_same]
  ring

theorem diffRow_analytic {g : ℂ → ℂ} (ag : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (diffRow g) 0 := by
  have h := ag.dslope 0
  have an : AnalyticAt ℂ (fun t : ℂ => -t) 0 := analyticAt_id.neg
  exact (h.comp_of_eq an neg_zero).neg.fun_sub h

namespace Cover
variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)
    {r : Fin d → ℕ} {f : Fin d → Y → ℂ} {b : ℂ}

theorem label_analytic (hf : ∀ j, f j ∈ C.sec (r j)) (x : C.Fiber b)
    (i : Option (C.Fiber b)) (j : Fin d) :
    AnalyticAt ℂ (fun t => f j (C.branch_label x t i)) 0 := by
  cases i with
  | none =>
    exact (C.finite_analytic hf x j).comp_of_eq
      (show AnalyticAt ℂ (fun t : ℂ => -t) 0 from analyticAt_id.neg) neg_zero
  | some y =>
    by_cases e : y = x
    · subst y
      simp only [label_pos]
      exact C.finite_analytic hf x j
    simp only [branch_label,ite_eq_right e]
    exact (C.finite_analytic hf y j).comp_of_eq
      (show AnalyticAt ℂ (fun t : ℂ => t^2) 0 from analyticAt_id.pow 2)
      (zero_pow two_ne_zero)

/-- Replace the colliding negative row by the analytically extended
divided difference of the two colliding rows. -/
def jetMat (f : Fin d → Y → ℂ) (x : C.Fiber b) (e : Fin d ≃ Option (C.Fiber b))
    (t : ℂ) : Mat d :=
  (evalMat f (C.branch_label x t ∘ e)).updateRow (e.symm none)
    (fun j => diffRow (f j ∘ C.s x.val) t)

theorem jetMat_row (f : Fin d → Y → ℂ) (x : C.Fiber b)
    (e : Fin d ≃ Option (C.Fiber b)) (t : ℂ) :
    let M := evalMat f (C.branch_label x t ∘ e)
    M (e.symm none) = M (e.symm (some x)) +
      t • (fun j => diffRow (f j ∘ C.s x.val) t) := by
  intro M
  funext j
  simp only [M,evalMat,Matrix.of_apply,Function.comp_apply,e.apply_symm_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,label_pos]
  exact diffRow_factor (f j ∘ C.s x.val) t

theorem jetMat_an (hf : ∀ j, f j ∈ C.sec (r j)) (x : C.Fiber b)
    (e : Fin d ≃ Option (C.Fiber b)) (l j : Fin d) :
    AnalyticAt ℂ (fun t => C.jetMat f x e t l j) 0 := by
  by_cases il : l = e.symm none
  · subst l
    simp only [jetMat,Matrix.updateRow_self]
    exact diffRow_analytic (C.finite_analytic hf x j)
  simp only [jetMat,Matrix.updateRow_ne il]
  exact C.label_analytic hf x (e l) j

theorem jetMat_det (hj : C.JetIndependent f) (x : C.Fiber b) (hx : C.e x.val = 2)
    (e : Fin d ≃ Option (C.Fiber b)) : (C.jetMat f x e 0).det ≠ 0 := by
  apply det_of_jets
  intro v hv
  apply hj b v
  · intro z hz
    let a : C.Fiber b := ⟨z,hz⟩
    have il : e.symm (some a) ≠ e.symm none := e.symm.injective.ne (by simp)
    simpa only [jetMat,Matrix.updateRow_ne il,evalMat,Matrix.of_apply,Function.comp_apply,
      e.apply_symm_apply,label_center] using hv (e.symm (some a))
  intro z hz he
  have px : C.p x.val = ↑b := x.property
  have eq : z = x.val := C.unique _ _ (hz.trans px.symm) he hx
  rw [eq]
  have e0 := hv (e.symm none)
  simp only [jetMat,Matrix.updateRow_self,diffRow_zero] at e0
  apply (mul_eq_zero.mp (show (-2 : ℂ) * ∑ j, v j * deriv (f j ∘ C.s x.val) 0 = 0 from ?_)).resolve_left
    (by norm_num)
  rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _)).trans e0

theorem discr_branch [T2Space Y] (hf : ∀ j, f j ∈ C.sec (r j))
    (hj : C.JetIndependent f) {b : ℂ} (hb : b ∈ C.D) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.discriminant f (b + t) = t * u t := by
  obtain ⟨y,py,hy⟩ := (C.bad b).mp hb
  let x : C.Fiber b := ⟨y,py⟩
  obtain ⟨e⟩ := C.branch_equiv hb
  let M := fun t => evalMat f (C.branch_label x t ∘ e)
  let N := C.jetMat f x e
  have fact (t : ℂ) : (M t).det = t * (N t).det :=
    det_factor (e.symm.injective.ne (by simp)) (C.jetMat_row f x e t)
  have an : AnalyticAt ℂ (fun t => (N t).det) 0 := analytic_det (C.jetMat_an hf x e)
  have ne : (N 0).det ≠ 0 := C.jetMat_det hj x hy e
  refine descend (g := fun t => C.discriminant f (b + t))
    (u := fun t => (N t).det ^ 2) (an.pow 2) (pow_ne_zero 2 ne) ?_
  filter_upwards [C.branch_labels x hy e] with t ht
  rw [C.discr_label f ht]
  change (M t).det ^ 2 = _
  rw [fact,mul_pow]

end Cover
end Schubert.BHol
