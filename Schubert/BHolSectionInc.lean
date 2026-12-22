module

public import Schubert.BHolData

@[expose] public section

/-!
# The natural inclusion of spaces of sections

The inclusion changes the stored leading values at infinity to zero.
A section in its image is recovered by taking a divided difference
in the reciprocal coordinate at each point above infinity.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology
open scoped Classical OnePoint

variable {Y : Type} [TopologicalSpace Y] {d n m : ℕ} (C : Cover Y d)

/-- The local representative near a point over infinity. -/
def germ (n : ℕ) (f : Y → ℂ) (y : Y) (t : ℂ) :=
  if t = 0 then f y else t^n * f (C.s y t)

@[simp] theorem germ_zero (n : ℕ) (f : Y → ℂ) (y : Y) :
    C.germ n f y 0 = f y := by simp [germ]

theorem germ_analytic (f : C.sec n) (y : Y) (hy : C.p y = ∞) :
    AnalyticAt ℂ (C.germ n f.val y) 0 := f.property.2 y hy

theorem analytic_comp {b : ℂ} (f : C.sec n) (y : Y) (hy : C.p y = ↑b) :
    AnalyticAt ℂ (f.val ∘ C.s y) 0 :=
  f.property.1 y (hy ▸ OnePoint.coe_ne_infty b)

/-- A degree n section is determined by its affine values. -/
theorem affine_ext (f g : C.sec n) (eq : ∀ y, C.p y ≠ ∞ → f.val y = g.val y) :
    f = g := by
  ext y
  by_cases hy : C.p y = ∞
  · have same : C.germ n f.val y =ᶠ[𝓝[≠] 0] C.germ n g.val y := by
      filter_upwards [C.infinite y hy,eventually_mem_nhdsWithin] with t ht hne
      have z : t ≠ 0 := hne
      simp only [germ,ite_eq_right z,eq _ (show C.p (C.s y t) ≠ ∞ by rw [ht]; simp)]
    have := tendsto_nhds_unique_of_eventuallyEq
      (C.germ_analytic f y hy).continuousAt.continuousWithinAt
      (C.germ_analytic g y hy).continuousAt.continuousWithinAt same
    simpa only [germ_zero] using this
  exact eq y hy

theorem near_finite (y : Y) (hy : C.p y ≠ ∞) : ∀ᶠ t in 𝓝 0, C.p (C.s y t) ≠ ∞ := by
  have tend : Tendsto (C.s y) (𝓝 0) (𝓝 y) := (C.param y).2.1.le
  exact tend.eventually (C.cont.continuousAt.eventually_ne hy)

/-- Inclusion of degree n into degree n + 1. -/
def inc (n : ℕ) : C.sec n →ₗ[ℂ] C.sec (n+1) where
  toFun f := ⟨fun y => if C.p y = ∞ then 0 else f.val y,by
    constructor
    · intro y hy
      apply (f.property.1 y hy).congr
      filter_upwards [C.near_finite y hy] with t ht
      simp only [Function.comp_apply,ite_eq_right ht]
    intro y hy
    apply (analyticAt_id.fun_mul (C.germ_analytic f y hy)).congr
    filter_upwards [eventually_nhdsWithin_iff.mp (C.infinite y hy)] with t ht
    by_cases z : t = 0
    · simp [z,hy]
    simp only [germ,id_eq,ite_eq_right z,ht z,OnePoint.coe_ne_infty,ite_false,pow_succ']
    rw [mul_assoc]⟩
  map_add' f g := by
    ext y
    simp only [Submodule.coe_add,Pi.add_apply]
    split <;> simp
  map_smul' c f := by
    ext y
    simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,Pi.smul_apply]
    split <;> simp

theorem inc_apply (f : C.sec n) (y : Y) :
    (C.inc n f).val y = if C.p y = ∞ then 0 else f.val y := rfl

theorem inc_inj (n : ℕ) : Function.Injective (C.inc n) := by
  intro f g he
  apply C.affine_ext
  intro y hy
  have := congrArg (fun u : C.sec (n+1) => u.val y) he
  simpa only [inc_apply,ite_eq_right hy] using this

theorem inc_range (f : C.sec (n+1)) :
    f ∈ LinearMap.range (C.inc n) ↔ ∀ y, C.p y = ∞ → f.val y = 0 := by
  constructor
  · rintro ⟨g,rfl⟩ y hy
    rw [inc_apply,ite_eq_left hy]
  intro van
  let g (y : Y) := if C.p y = ∞ then deriv (C.germ (n+1) f.val y) 0 else f.val y
  have good : g ∈ C.sec n := by
    constructor
    · intro y hy
      apply (f.property.1 y hy).congr
      filter_upwards [C.near_finite y hy] with t ht
      simp only [Function.comp_apply,g,ite_eq_right ht]
    intro y hy
    apply ((C.germ_analytic f y hy).dslope 0).congr
    filter_upwards [eventually_nhdsWithin_iff.mp (C.infinite y hy)] with t ht
    by_cases z : t = 0
    · simp [z,g,hy]
    apply mul_left_cancel₀ z
    have factor := sub_smul_dslope (C.germ (n+1) f.val y) 0 t
    rw [sub_zero,smul_eq_mul,germ_zero,van y hy,sub_zero] at factor
    rw [factor]
    simp only [germ,g,ite_eq_right z,ht z,OnePoint.coe_ne_infty,ite_false,pow_succ',mul_assoc]
  refine ⟨⟨g,good⟩,?_⟩
  ext y
  rw [inc_apply]
  by_cases hy : C.p y = ∞ <;> simp [g,hy,van]

end Schubert.BHol.Cover

