module

public import Schubert.BDiffHolChart
public import Schubert.BDiffRegularSpace

@[expose] public section

/-! # The trace model computes the space of actual holomorphic one-forms

The forward map records the coefficient relative to the differential
of the projection on ordinary finite fibers, storing zero elsewhere.
Its inverse fills in every missing covector by the analytic extension
of the coefficient in the centered graph chart.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology BForm BGen
open scoped Classical OnePoint

variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)

/-- Retain ordinary finite coefficients and store zero on exceptional fibers. -/
def record : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun c y := if C.Ordinary y then c y else 0
  map_add' c c' := by
    funext y
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' a c := by
    funext y
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp

theorem record_ordinary (c : Y → ℂ) {y : Y} (ho : C.Ordinary y) :
    C.record c y = c y := ite_eq_left ho

theorem record_infinity (c : Y → ℂ) {y : Y} (hy : C.p y = ∞) :
    C.record c y = 0 := by
  refine ite_eq_right ?_
  rintro ⟨b,_,hb⟩
  exact OnePoint.coe_ne_infty _ (hb.symm.trans hy)

theorem record_bad (c : Y → ℂ) {y : Y} {b : ℂ} (hb : b ∈ C.D) (hy : C.p y = ↑b) :
    C.record c y = 0 := by
  refine ite_eq_right ?_
  rintro ⟨a,ha,he⟩
  exact ha (OnePoint.coe_injective (hy.symm.trans he) ▸ hb)

theorem record_near (c : Y → ℂ) (y : Y) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.record c (C.s y t) = c (C.s y t) :=
  (C.punctured_ordinary y).mono (fun _ h => C.record_ordinary c h)

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {H : Y → Submodule ℂ V} (A : ∀ y, Patch E H y)
    (eq : ∀ y, (A y).e.symm =ᶠ[𝓝 (0 : ℂ)] C.s y)

include eq

theorem record_mem {c : Y → ℂ} (hc : c ∈ Hol A) : C.record c ∈ C.omega := by
  refine ⟨fun _ hy => C.record_infinity c hy,fun _ hb _ hy => C.record_bad c hb hy,?_,?_,?_⟩
  · intro b hb y hy
    have ho : C.Ordinary y := ⟨b,hb,hy⟩
    apply ((hc y).congr (C.coeff_ordinary A eq c y ho)).congr
    filter_upwards [eventually_nhdsWithin_iff.mp (C.record_near c y)] with t ht
    by_cases h : t = 0
    · subst t
      rw [Function.comp_apply,Function.comp_apply,C.param_center,C.record_ordinary c ho]
    exact (ht h).symm
  · intro b _ y hy
    have ne : (C.e y : ℂ) ≠ 0 := by
      rcases C.degree y with h|h <;> norm_num [h]
    refine ⟨_,(analyticAt_const (v := (C.e y : ℂ)⁻¹)).fun_mul (hc y),?_⟩
    filter_upwards [C.coeff_affine A eq c y hy,C.record_near c y] with t ht he
    rw [he,ht,inv_mul_cancel_left₀ ne]
  intro y hy
  refine ⟨_,(hc y).fun_neg,?_⟩
  filter_upwards [C.coeff_infinite A eq c y hy,C.record_near c y] with t ht he
  rw [he,ht,neg_neg]

/-- A chart extension whose center agrees with the stored coefficient
at every ordinary point. -/
theorem extend_coeff {F : Y → ℂ} (hF : F ∈ C.omega) (y : Y) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧
      coeff (fun z => (A z).e) F y =ᶠ[𝓝[≠] (0 : ℂ)] u ∧
      (C.Ordinary y → u 0 = F y) := by
  obtain ⟨_,_,ha,hb,hi⟩ := C.mem_omega.mp hF
  by_cases ho : C.Ordinary y
  · obtain ⟨b,h,hy⟩ := ho
    refine ⟨_,ha b h y hy,(C.coeff_ordinary A eq F y ⟨b,h,hy⟩).filter_mono
      nhdsWithin_le_nhds,fun _ => ?_⟩
    rw [Function.comp_apply,C.param_center]
  by_cases hy : C.p y = ∞
  · obtain ⟨u,au,hu⟩ := hi y hy
    refine ⟨_,au.fun_neg,?_,fun h => (ho h).elim⟩
    filter_upwards [hu,C.coeff_infinite A eq F y hy] with t ht he
    rw [he,ht]
  obtain ⟨b,he⟩ := OnePoint.ne_infty_iff_exists.mp hy
  have bad : b ∈ C.D := by_contra fun n => ho ⟨b,n,he.symm⟩
  obtain ⟨u,au,hu⟩ := (hb b bad y he.symm).smul (C.e y)
  refine ⟨u,au,?_,fun h => (ho h).elim⟩
  filter_upwards [hu,C.coeff_affine A eq F y he.symm] with t ht hv
  exact hv.trans ht

theorem record_surj {F : Y → ℂ} (hF : F ∈ C.omega) :
    ∃ c ∈ Hol A, C.record c = F := by
  choose u au hu he using C.extend_coeff A eq hF
  let c : Y → ℂ := fun y => u y 0
  refine ⟨c,?_,?_⟩
  · intro y
    apply (au y).congr
    filter_upwards [eventually_nhdsWithin_iff.mp (hu y),
      eventually_nhdsWithin_iff.mp (C.chart_ordinary A eq y)] with t ht ho
    by_cases h : t = 0
    · subst t
      exact (coeff_zero A c y).symm
    rw [← ht h]
    unfold coeff
    rw [show c ((A y).e.symm t) = _ from he _ (ho h)]
  funext y
  by_cases ho : C.Ordinary y
  · exact (C.record_ordinary c ho).trans (he y ho)
  by_cases hy : C.p y = ∞
  · exact (C.record_infinity c hy).trans (hF.1 y hy).symm
  obtain ⟨b,hb⟩ := OnePoint.ne_infty_iff_exists.mp hy
  have bad : b ∈ C.D := by_contra fun n => ho ⟨b,n,hb.symm⟩
  exact (C.record_bad c bad hb.symm).trans (hF.2.1 b bad y hb.symm).symm

/-- No information is lost by discarding the exceptional center values. -/
theorem hol_equiv : Nonempty (Hol A ≃ₗ[ℂ] C.omega) := by
  let L : Hol A →ₗ[ℂ] C.omega :=
    (C.record.comp (Hol A).subtype).codRestrict C.omega (fun c => C.record_mem A eq c.property)
  refine ⟨LinearEquiv.ofBijective L ⟨?_,?_⟩⟩
  · intro c c' h
    have e : C.record c.val = C.record c'.val := congrArg Subtype.val h
    apply Subtype.ext
    funext y
    apply hol_center_eq A c.property c'.property y
    filter_upwards [C.chart_ordinary A eq y] with t ht
    rw [← C.record_ordinary c.val ht,← C.record_ordinary c'.val ht,e]
  intro F
  obtain ⟨c,hc,he⟩ := C.record_surj A eq F.property
  exact ⟨⟨c,hc⟩,Subtype.ext he⟩

end Schubert.BHol.Cover
