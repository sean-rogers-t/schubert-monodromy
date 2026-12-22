module

public import Schubert.BDiffRegularMatrix
public import Schubert.BHolDiscRegular

@[expose] public section

/-!
# Trace coordinates at ordinary points and at infinity

Near an ordinary value, evaluating the sections on all sheets gives an
invertible analytic matrix. At infinity multiply each column by the
power corresponding to its height. The leading columns then certify
invertibility, and the factor from the differential is common to all
sheets.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology
open scoped OnePoint

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {d : ℕ} (C : Cover Y d)
    {r : Fin d → ℕ} {f : Fin d → Y → ℂ} {F : Y → ℂ} {B : Fin d → ℂ → ℂ}

private theorem analytic_translate (g : ℂ → ℂ) (b : ℂ) :
    AnalyticAt ℂ g b ↔ AnalyticAt ℂ (fun t => g (b+t)) 0 := by
  constructor
  · intro h
    exact h.comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero b)
  intro h
  have a : AnalyticAt ℂ (fun t : ℂ => t - b) b := analyticAt_id.fun_sub analyticAt_const
  simpa only [Function.comp_def,add_sub_cancel] using h.comp_of_eq a (sub_self b)

omit [T2Space Y] in
theorem regular_det (hj : C.JetIndependent f) {b : ℂ} (hb : b ∉ C.D)
    (e : Fin d ≃ C.Fiber b) : (evalMat f (fun i => (e i).val)).det ≠ 0 := by
  apply det_of_jets
  intro v hv
  refine hj b v ?_ (fun y hy he => (hb ((C.bad b).mpr ⟨y,hy,he⟩)).elim)
  intro y hy
  obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
  simpa only [evalMat,Matrix.of_apply,hi] using hv i

theorem regular_labels {b : ℂ} (hb : b ∉ C.D) (e : Fin d ≃ C.Fiber b) :
    ∀ᶠ t in 𝓝 (0 : ℂ), C.Label (b+t) (fun i => C.s (e i).val t) := by
  let a := fun i => (e i).val
  have ai : Function.Injective a := Subtype.val_injective.comp e.injective
  have ap (i) : C.p (a i) = ↑b := (e i).property
  have near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.Label (b+t) (fun i => C.s (a i) t) := by
    apply C.simple_labels ai
    refine eventually_all.mpr fun i => ?_
    have ord : C.e (a i) = 1 :=
      (C.degree _).resolve_right (fun h => hb ((C.bad b).mpr ⟨a i,ap i,h⟩))
    have h := C.finite (a i) b (ap i)
    simp only [ord,pow_one] at h
    exact h.filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_nhdsWithin_iff.mp near] with t ht
  by_cases eq : t = 0
  · subst t
    simp only [C.param_center,add_zero]
    exact ⟨ai,ap⟩
  exact ht eq

theorem trace_regular (hf : ∀ j, f j ∈ C.sec (r j)) (hj : C.JetIndependent f)
    (h : C.Trace f F B) (b : ℂ) (hb : b ∉ C.D) :
    (∀ j, AnalyticAt ℂ (B j) b) ↔ ∀ y, C.p y = ↑b → AnalyticAt ℂ (F ∘ C.s y) 0 := by
  obtain ⟨e⟩ := C.regular_equiv hb
  let M (t) := evalMat f (fun i => C.s (e i).val t)
  have ha (i j) : AnalyticAt ℂ (fun t => M t i j) 0 := C.finite_analytic hf (e i) j
  have hd : (M 0).det ≠ 0 := by
    simpa only [M,C.param_center] using C.regular_det hj hb e
  have iff := analytic_sum_iff (M:=M) (B:=fun j t => B j (b+t))
    (F:=fun i => F ∘ C.s (e i).val) ha hd ((C.regular_labels hb e).mono fun t ht => h _ _ ht)
  constructor
  · intro an y hy
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    have a := iff.mp (fun j => (analytic_translate _ _).mp (an j)) i
    rwa [hi] at a
  intro an j
  exact (analytic_translate _ _).mpr (iff.mpr (fun i => an _ (e i).property) j)

theorem trace_infty (hf : ∀ j, f j ∈ C.sec (r j))
    (hl : LinearIndependent ℂ (fun j => C.lead (f j))) (h : C.Trace f F B) :
    (∀ j, Growth (r j) (B j)) ↔
      ∀ y, C.p y = ∞ → Extends (fun t => F (C.s y t) / t^2) := by
  let a := fun i => (C.inf i).val
  have ai : Function.Injective a := Subtype.val_injective.comp C.inf.injective
  have ap (i) : C.p (a i) = ∞ := (C.inf i).property
  let M : ℂ → Mat d := fun t => Matrix.of fun i j =>
    if t = 0 then f j (a i) else t ^ r j * f j (C.s (a i) t)
  have ha (i j) : AnalyticAt ℂ (fun t => M t i j) 0 := (hf j).2 (a i) (ap i)
  have hd : (M 0).det ≠ 0 := by
    apply det_of_indep
    have eq : (M 0).col = fun j => C.lead (f j) := by
      funext j i
      change (if (0 : ℂ) = 0 then _ else _) = _
      rw [ite_eq_left (rfl : (0 : ℂ) = 0)]
      rfl
    rwa [eq]
  have near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.Label t⁻¹ (fun i => C.s (a i) t) :=
    C.simple_labels (p := fun t => t⁻¹) ai (eventually_all.mpr fun i => C.infinite _ (ap i))
  let U := fun j (t : ℂ) => t ^ r j * B j t⁻¹ / t^2
  let V := fun i (t : ℂ) => F (C.s (a i) t) / t^2
  have eq : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ j, U j t = ∑ i, M t i j * V i t := by
    filter_upwards [near,self_mem_nhdsWithin] with t ht nt j
    have ne : t ≠ 0 := nt
    dsimp only [U]
    rw [h _ _ ht j,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [M,V,Matrix.of_apply,ite_eq_right ne,mul_assoc,mul_div_assoc]
  have iff := extends_sum_iff ha hd eq
  constructor
  · intro hu y hy
    obtain ⟨i,hi⟩ := C.inf.surjective (⟨y,hy⟩ : ↥(C.p ⁻¹' {∞}))
    have eq' : a i = y := congrArg Subtype.val hi
    rw [← eq']
    exact iff.mp hu i
  intro hv
  exact iff.mpr (fun i => hv _ (ap i))

end Schubert.BHol.Cover
