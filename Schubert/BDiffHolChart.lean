module

public import Schubert.BDiffHolBasic
public import Schubert.BDiffData

@[expose] public section

/-! # The base differential in normalized graph charts

At every finite ordinary center the projection itself is a centered
parameter up to translation. This identifies its derivative in another
chart with the transition derivative to that center.
-/

noncomputable section
namespace Schubert.BHol.Cover
open Filter Topology BForm BGen
open scoped Classical OnePoint

variable {Y : Type} [TopologicalSpace Y] {d : ℕ} (C : Cover Y d)

/-- Points above the finite unbranched base locus. -/
def Ordinary (y : Y) : Prop := ∃ b ∉ C.D, C.p y = ↑b

theorem ordinary_index {y : Y} (h : C.Ordinary y) : C.e y = 1 := by
  obtain ⟨b,hb,hy⟩ := h
  exact (C.degree y).resolve_right (fun he => hb ((C.bad b).mpr ⟨y,hy,he⟩))

theorem punctured_ordinary (y : Y) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.Ordinary (C.s y t) := by
  by_cases h : C.p y = ∞
  · have lim : Tendsto (fun t : ℂ => t⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_nhdsNE_zero
    filter_upwards [C.infinite y h,lim C.finite_D.isCompact.compl_mem_cocompact] with t ht hn
    exact ⟨_,hn,ht⟩
  obtain ⟨b,hb⟩ := OnePoint.ne_infty_iff_exists.mp h
  have ne : C.e y ≠ 0 := by rcases C.degree y with h|h <;> omega
  have lim : Tendsto (fun t : ℂ => b + t^(C.e y)) (𝓝 0) (𝓝 b) := by
    simpa only [id_eq,zero_pow ne,add_zero] using
      ((tendsto_id (x := 𝓝 (0 : ℂ))).pow (C.e y)).const_add b
  have good : ∀ᶠ t in 𝓝 (0 : ℂ), b + t^(C.e y) ∉ C.D \ {b} :=
    lim (C.finite_D.sdiff.isClosed.isOpen_compl.mem_nhds (by simp))
  filter_upwards [(C.finite _ b hb.symm).filter_mono nhdsWithin_le_nhds,
    good.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hg hn
  refine ⟨_,fun hbad => hg ⟨hbad,?_⟩,ht⟩
  exact fun he => pow_ne_zero (C.e y) (show t ≠ 0 from hn)
    (add_left_cancel ((show b + t^(C.e y) = b from he).trans (add_zero b).symm))

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {H : Y → Submodule ℂ V} (A : ∀ y, Patch E H y)
    (eq : ∀ y, (A y).e.symm =ᶠ[𝓝 (0 : ℂ)] C.s y)

include eq

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem chart_ordinary (y : Y) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.Ordinary ((A y).e.symm t) := by
  filter_upwards [(eq y).filter_mono nhdsWithin_le_nhds,C.punctured_ordinary y] with t he ho
  exact he.symm ▸ ho

theorem chart_deriv (y : Y) {t : ℂ} (ht : t ∈ (A y).e.target)
    (ho : C.Ordinary ((A y).e.symm t)) {v : ℂ → ℂ}
    (hv : ∀ᶠ s in 𝓝 t, C.p ((A y).e.symm s) = ↑(v s)) :
    deriv ((A ((A y).e.symm t)).e ∘ (A y).e.symm) t = deriv v t := by
  let z := (A y).e.symm t
  let φ := (A z).e ∘ (A y).e.symm
  have h : t ∈ ((A y).e.symm.trans (A z).e).source := ⟨ht,(A z).mem⟩
  have a : AnalyticAt ℂ φ t := (A y).transition (A z) t h
  have z0 : φ t = 0 := (A z).zero
  have lim : Tendsto φ (𝓝 t) (𝓝 0) := z0 ▸ a.continuousAt.tendsto
  have e1 : C.e z = 1 := C.ordinary_index ho
  obtain ⟨b,_,hz⟩ := ho
  have loc : ∀ᶠ u in 𝓝 (0 : ℂ), C.p ((A z).e.symm u) = ↑(b+u) := by
    filter_upwards [eq z,C.finite z b hz] with u hu hp
    rw [hu,hp,e1,pow_one]
  have e : (fun s => b + φ s) =ᶠ[𝓝 t] v := by
    filter_upwards [hv,lim.eventually loc,
      ((A y).e.symm.trans (A z).e).open_source.mem_nhds h] with s hs hp hm
    have he : (A z).e.symm (φ s) = (A y).e.symm s := (A z).e.left_inv hm.2
    rw [he,hs] at hp
    exact OnePoint.coe_injective hp.symm
  exact ((a.differentiableAt.hasDerivAt.const_add b).deriv).symm.trans e.deriv_eq

/-- In an affine chart the derivative is e times t to the power e - 1. -/
theorem coeff_affine (c : Y → ℂ) (y : Y) {b : ℂ} (hy : C.p y = ↑b) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), coeff (fun z => (A z).e) c y t =
      (C.e y : ℂ) * (t^(C.e y - 1) * c (C.s y t)) := by
  have loc : (C.p ∘ (A y).e.symm) =ᶠ[𝓝 (0 : ℂ)] (fun t => ↑(b + t^C.e y)) := by
    filter_upwards [eq y,C.finite y b hy] with t ht hp
    rw [Function.comp_apply,ht,hp]
  filter_upwards [loc.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds,
    C.chart_ordinary A eq y, (eq y).filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds ((A y).e.open_target.mem_nhds (zero_mem A y))]
    with t hv ho he ht
  unfold coeff
  rw [C.chart_deriv A eq y ht ho (v := fun t => b + t^C.e y) hv,
    ((hasDerivAt_pow _ _).const_add b).deriv,he]
  ring

/-- In the reciprocal variable the derivative is -1/t². -/
theorem coeff_infinite (c : Y → ℂ) (y : Y) (hy : C.p y = ∞) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), coeff (fun z => (A z).e) c y t = -(c (C.s y t) / t^2) := by
  have loc : ∀ᶠ t in 𝓝[≠] (0 : ℂ), C.p ((A y).e.symm t) = ↑(t⁻¹) := by
    filter_upwards [(eq y).filter_mono nhdsWithin_le_nhds,C.infinite y hy] with t ht hp
    rw [ht,hp]
  filter_upwards [(eventually_eventually_nhds.mpr
    (eventually_nhdsWithin_iff.mp loc)).filter_mono nhdsWithin_le_nhds,
    C.chart_ordinary A eq y, (eq y).filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds ((A y).e.open_target.mem_nhds (zero_mem A y)),
    self_mem_nhdsWithin] with t hv ho he ht hn
  have nt : t ≠ 0 := hn
  have law : ∀ᶠ s in 𝓝 t, C.p ((A y).e.symm s) = ↑(s⁻¹) := by
    filter_upwards [hv,isOpen_compl_singleton.mem_nhds nt] with s h n
    exact h n
  unfold coeff
  rw [C.chart_deriv A eq y ht ho (v := fun t => t⁻¹) law,
    (hasDerivAt_inv nt).deriv,he,div_eq_mul_inv,mul_neg]

theorem coeff_ordinary (c : Y → ℂ) (y : Y) (ho : C.Ordinary y) :
    coeff (fun z => (A z).e) c y =ᶠ[𝓝 (0 : ℂ)] c ∘ C.s y := by
  have e := C.ordinary_index ho
  obtain ⟨b,_,hy⟩ := ho
  filter_upwards [eventually_nhdsWithin_iff.mp (C.coeff_affine A eq c y hy)] with t ht
  by_cases h : t = 0
  · subst t
    rw [coeff_zero,Function.comp_apply,C.param_center]
  simpa only [e,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,Function.comp_apply] using ht h

end Schubert.BHol.Cover
