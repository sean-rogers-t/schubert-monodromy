module

public import Schubert.BDiffData

@[expose] public section

/-!
# Solving the trace equations in analytic germs

Replacing a row by the trace vector and dividing by the determinant
recovers a single sheet. This works with equations on the full germ
or punctured equations between functions admitting analytic extensions.
-/

noncomputable section
namespace Schubert.BHol
open Filter Topology

variable {d : ℕ} {M : ℂ → Mat d} {B F : Fin d → ℂ → ℂ}

private theorem solve_row (A : Mat d) (det : A.det ≠ 0) (b v : Fin d → ℂ)
    (eq : ∀ j, b j = ∑ i, A i j * v i) (i : Fin d) :
    v i = (A.updateRow i b).det / A.det := by
  have e : b = ∑ k, v k • A k := by
    funext j
    rw [eq,Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [e,Matrix.det_updateRow_sum,smul_eq_mul,mul_div_cancel_right₀ _ det]

private theorem analytic_row (ha : ∀ i j, AnalyticAt ℂ (fun t => M t i j) 0)
    (hd : (M 0).det ≠ 0) (hb : ∀ j, AnalyticAt ℂ (B j) 0) (i : Fin d) :
    AnalyticAt ℂ (fun t => ((M t).updateRow i (fun j => B j t)).det / (M t).det) 0 := by
  apply AnalyticAt.fun_div _ (analytic_det ha) hd
  apply analytic_det
  intro k j
  by_cases e : k = i
  · subst k
    simpa only [Matrix.updateRow_self] using hb j
  simpa only [Matrix.updateRow_ne e] using ha k j

theorem analytic_sum_iff (ha : ∀ i j, AnalyticAt ℂ (fun t => M t i j) 0)
    (hd : (M 0).det ≠ 0)
    (eq : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, B j t = ∑ i, M t i j * F i t) :
    (∀ j, AnalyticAt ℂ (B j) 0) ↔ ∀ i, AnalyticAt ℂ (F i) 0 := by
  constructor
  · intro hb i
    apply (analytic_row ha hd hb i).congr
    filter_upwards [eq,(analytic_det ha).continuousAt.eventually_ne hd] with t ht nd
    exact (solve_row (M t) nd (fun j => B j t) (fun k => F k t) ht i).symm
  intro hf j
  apply (Finset.analyticAt_fun_sum Finset.univ (fun i _ => (ha i j).fun_mul (hf i))).congr
  exact eq.mono fun _ h => (h j).symm

theorem extends_sum_iff (ha : ∀ i j, AnalyticAt ℂ (fun t => M t i j) 0)
    (hd : (M 0).det ≠ 0)
    (eq : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ j, B j t = ∑ i, M t i j * F i t) :
    (∀ j, Extends (B j)) ↔ ∀ i, Extends (F i) := by
  constructor
  · intro hb
    choose g ag eg using hb
    intro i
    refine ⟨_,analytic_row ha hd ag i,?_⟩
    filter_upwards [eq,eventually_all.mpr eg,
      ((analytic_det ha).continuousAt.eventually_ne hd).filter_mono nhdsWithin_le_nhds]
      with t ht he nd
    exact solve_row (M t) nd (fun j => g j t) (fun k => F k t)
      (fun j => (he j).symm.trans (ht j)) i
  intro hf
  choose g ag eg using hf
  intro j
  refine ⟨_,Finset.analyticAt_fun_sum Finset.univ (fun i _ => (ha i j).fun_mul (ag i)),?_⟩
  filter_upwards [eq,eventually_all.mpr eg] with t ht he
  exact (ht j).trans (Finset.sum_congr rfl fun i _ => congrArg (M t i j * ·) (he i))

end Schubert.BHol
