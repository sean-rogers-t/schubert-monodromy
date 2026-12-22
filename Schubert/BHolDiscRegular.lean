module

public import Schubert.BHolDiscBasic

@[expose] public section

/-! # Regular finite fibers and the fiber at infinity -/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology Set
open scoped Classical OnePoint

variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)
    {r : Fin d → ℕ} {f : Fin d → Y → ℂ}

theorem regular_equiv {b : ℂ} (hb : b ∉ C.D) : Nonempty (Fin d ≃ C.Fiber b) := by
  let := (C.fin ↑b).fintype
  refine ⟨(Fintype.equivFinOfCardEq ?_).symm⟩
  rw [← Nat.card_eq_fintype_card]
  simpa only [ite_eq_right hb,add_zero] using C.size b

theorem finite_analytic (hf : ∀ j, f j ∈ C.sec (r j)) {b : ℂ} (y : C.Fiber b) (j : Fin d) :
    AnalyticAt ℂ (f j ∘ C.s y) 0 := by
  have p : C.p y.val = ↑b := y.property
  exact (hf j).1 y.val (by rw [p]; exact OnePoint.coe_ne_infty _)

/-- The jet condition at an ordinary fiber is precisely invertibility of
the matrix of evaluations there. -/
theorem discr_regular [T2Space Y] (hf : ∀ j, f j ∈ C.sec (r j))
    (hj : C.JetIndependent f) {b : ℂ} (hb : b ∉ C.D) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), C.discriminant f (b + t) = u t := by
  obtain ⟨e⟩ := C.regular_equiv hb
  let a := fun i => (e i).val
  have ai : Function.Injective a := Subtype.val_injective.comp e.injective
  have ap (i) : C.p (a i) = ↑b := (e i).property
  have ord (i) : C.e (a i) = 1 :=
    (C.degree _).resolve_right (fun h => hb ((C.bad b).mpr ⟨a i,ap i,h⟩))
  let A := fun t => evalMat f (fun i => C.s (a i) t)
  have an : AnalyticAt ℂ (fun t => (A t).det) 0 :=
    analytic_det (fun i j => C.finite_analytic hf (e i) j)
  have n : (A 0).det ≠ 0 := by
    apply det_of_jets
    intro v hv
    refine hj b v ?_ (fun y hy he => (hb ((C.bad b).mpr ⟨y,hy,he⟩)).elim)
    intro y hy
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    have eq : a i = y := congrArg Subtype.val hi
    simpa only [A,evalMat,Matrix.of_apply,C.param_center,eq] using hv i
  have near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.Label (b+t) (fun i => C.s (a i) t) := by
    apply C.simple_labels ai
    refine eventually_all.mpr fun i => ?_
    have h := C.finite (a i) b (ap i)
    simp only [ord,pow_one] at h
    exact h.filter_mono nhdsWithin_le_nhds
  refine ⟨fun t => (A t).det ^ 2,an.pow _,pow_ne_zero _ n,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp near] with t ht
  apply C.discr_label f
  by_cases h : t = 0
  · subst t
    simp only [C.param_center,add_zero]
    exact ⟨ai,ap⟩
  exact ht h

/-- At infinity each column contributes its own pole allowance. Invertibility
of the leading columns makes the total order exact after squaring. -/
theorem discr_infinity [T2Space Y] (hf : ∀ j, f j ∈ C.sec (r j))
    (hl : LinearIndependent ℂ (fun j => C.lead (f j))) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      C.discriminant f t⁻¹ = t ^ (-(↑(2 * ∑ j, r j : ℕ) : ℤ)) * u t := by
  let a := fun i => (C.inf i).val
  have ai : Function.Injective a := Subtype.val_injective.comp C.inf.injective
  have ap (i) : C.p (a i) = ∞ := (C.inf i).property
  let A : ℂ → Mat d := fun t => Matrix.of fun i j =>
    if t = 0 then f j (a i) else t ^ r j * f j (C.s (a i) t)
  have an : AnalyticAt ℂ (fun t => (A t).det) 0 :=
    analytic_det (fun i j => (hf j).2 (a i) (ap i))
  have n : (A 0).det ≠ 0 := by
    apply det_of_indep
    have eq : (A 0).col = fun j => C.lead (f j) := by
      funext j i
      change (if (0 : ℂ) = 0 then _ else _) = _
      rw [ite_eq_left (rfl : (0 : ℂ) = 0)]
      rfl
    rwa [eq]
  have near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.Label t⁻¹ (fun i => C.s (a i) t) :=
    C.simple_labels (p := fun t => t⁻¹) ai
      (eventually_all.mpr fun i => C.infinite _ (ap i))
  refine ⟨fun t => (A t).det ^ 2,an.pow _,pow_ne_zero _ n,?_⟩
  filter_upwards [near,self_mem_nhdsWithin] with t ht hn
  have nt : t ≠ 0 := hn
  let M := evalMat f (fun i => C.s (a i) t)
  have eq : A t = Matrix.of (fun i j => t ^ r j * M i j) := by
    ext i j
    simp only [A,Matrix.of_apply,ite_eq_right nt]
    rfl
  rw [C.discr_label f ht,eq,Matrix.det_mul_row,Finset.prod_pow_eq_pow_sum,mul_pow,
    zpow_neg,zpow_natCast,mul_comm 2 (∑ j, r j),pow_mul,
    inv_mul_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ nt))]

end Schubert.BHol.Cover
