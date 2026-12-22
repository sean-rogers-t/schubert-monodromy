module

public import Schubert.BDiffData
import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-!
# Entire functions with the differential growth bound

In heights zero and one the function tends to zero at infinity,
so Liouville's theorem kills it. At every higher height splitting
off the constant term reduces the height by one.
-/

noncomputable section
namespace Schubert.BHol
open Filter Topology Module

def poly (n : ℕ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | (∀ z, AnalyticAt ℂ f z) ∧ Growth n f}
  zero_mem' := by
    refine ⟨fun _ => analyticAt_const,0,analyticAt_const,?_⟩
    filter_upwards with t
    simp
  add_mem' := by
    rintro f g ⟨a,F,hF,e⟩ ⟨b,G,hG,h⟩
    refine ⟨fun z => (a z).add (b z),F+G,hF.add hG,?_⟩
    filter_upwards [e,h] with t ht gt
    simp only [Pi.add_apply,mul_add,add_div,ht,gt]
  smul_mem' := by
    rintro c f ⟨a,F,hF,e⟩
    refine ⟨fun z => (analyticAt_const (v:=c)).fun_smul (a z),c • F,
      (analyticAt_const (v:=c)).fun_smul hF,?_⟩
    filter_upwards [e] with t ht
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← ht]
    ring

theorem mem_poly {n : ℕ} {f : ℂ → ℂ} :
    f ∈ poly n ↔ (∀ z, AnalyticAt ℂ f z) ∧ Growth n f := Iff.rfl

theorem poly_eq_zero {n : ℕ} (small : n ≤ 1) (f : poly n) : f.val = 0 := by
  obtain ⟨a,F,hF,e⟩ := f.property
  have diff : Differentiable ℂ f.val := fun z => (a z).differentiableAt
  have limit : Tendsto (fun t : ℂ => t^(2-n) * F t) (𝓝[≠] 0) (𝓝 0) := by
    have c : ContinuousAt (fun t : ℂ => t^(2-n) * F t) 0 :=
      (continuousAt_id.pow _).mul hF.continuousAt
    have pos : 2-n ≠ 0 := by omega
    simpa only [zero_pow pos,zero_mul] using! (c.continuousWithinAt (s:={(0:ℂ)}ᶜ)).tendsto
  have inv : Tendsto (fun t : ℂ => f.val (t⁻¹)) (𝓝[≠] 0) (𝓝 0) := by
    apply limit.congr'
    filter_upwards [e,eventually_mem_nhdsWithin] with t ht ne
    have z : t ≠ 0 := ne
    rw [← ht,← mul_div_assoc,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega),
      mul_div_cancel_left₀ _ (pow_ne_zero _ z)]
  funext z
  change f.val z = 0
  apply diff.apply_eq_of_tendsto_cocompact
  rw [← Metric.cobounded_eq_cocompact]
  simpa only [Function.comp_def,inv_inv] using! inv.comp tendsto_inv₀_cobounded'

private theorem growth_step {n : ℕ} (a u t : ℂ) (ht : t ≠ 0) :
    t^(n+2) * (a + t⁻¹ * u) / t^2 = t^n * a + t^(n+1) * u / t^2 := by
  rw [pow_add,pow_succ]
  field_simp
  ring

theorem poly_cons (n : ℕ) (a : ℂ) (u : poly (n+1)) :
    (fun z => a + z * u.val z) ∈ poly (n+2) := by
  obtain ⟨an,U,hU,e⟩ := u.property
  refine ⟨fun z => analyticAt_const.fun_add (analyticAt_id.fun_mul (an z)),
    fun t => t^n * a + U t,by fun_prop,?_⟩
  filter_upwards [e,eventually_mem_nhdsWithin] with t ht ne
  rw [growth_step _ _ _ ne,ht]

theorem poly_tail (n : ℕ) (f : poly (n+2)) : dslope f.val 0 ∈ poly (n+1) := by
  obtain ⟨a,F,hF,e⟩ := f.property
  refine ⟨fun z => (a z).dslope 0,fun t => F t - t^n * f.val 0,by fun_prop,?_⟩
  filter_upwards [e,eventually_mem_nhdsWithin] with t ht ne
  have eq : f.val (t⁻¹) = f.val 0 + t⁻¹ * dslope f.val 0 (t⁻¹) := by
    rw [← sub_eq_iff_eq_add']
    simpa only [sub_zero,smul_eq_mul] using (sub_smul_dslope f.val 0 (t⁻¹)).symm
  rw [← ht,eq,growth_step _ _ _ ne,add_sub_cancel_left]

/-- The two parts of an entire function are its constant term
and the divided difference at zero. -/
def polyStep (n : ℕ) : (ℂ × poly (n+1)) ≃ₗ[ℂ] poly (n+2) where
  toFun v := ⟨_,poly_cons n v.1 v.2⟩
  invFun f := (f.val 0,⟨_,poly_tail n f⟩)
  left_inv v := by
    apply Prod.ext
    · change v.1 + 0 * v.2.val 0 = v.1
      simp
    apply Subtype.ext
    let F (z : ℂ) := v.1 + z * v.2.val z
    change dslope F 0 = v.2.val
    have off (z : ℂ) (ne : z ≠ 0) : dslope F 0 z = v.2.val z := by
      apply mul_left_cancel₀ ne
      simpa [F] using sub_smul_dslope F 0 z
    funext z
    by_cases h : z = 0
    · subst z
      have a := ((poly_cons n v.1 v.2).1 0).dslope 0
      exact tendsto_nhds_unique_of_eventuallyEq
        (a.continuousAt.continuousWithinAt (s:={(0:ℂ)}ᶜ))
        (v.2.property.1 0).continuousAt.continuousWithinAt
        (eventually_mem_nhdsWithin.mono fun t ht => off t ht)
    exact off z h
  right_inv f := by
    ext z
    change f.val 0 + z * dslope f.val 0 z = f.val z
    symm
    rw [← sub_eq_iff_eq_add']
    simpa only [sub_zero,smul_eq_mul] using (sub_smul_dslope f.val 0 z).symm
  map_add' v w := by
    ext z
    change (v.1 + w.1) + z * (v.2.val z + w.2.val z) =
      (v.1 + z * v.2.val z) + (w.1 + z * w.2.val z)
    ring
  map_smul' c v := by
    ext z
    change c * v.1 + z * (c * v.2.val z) = c * (v.1 + z * v.2.val z)
    ring

end Schubert.BHol

