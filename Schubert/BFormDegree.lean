module

public import Schubert.BValDegree

@[expose] public section

/-!
# Degree comparison for meromorphic differentials

Record a differential by its coefficients in centered coordinates. In
any one chart the coefficient at another point acquires the derivative
of the coordinate change. In the quotient of two differentials these
factors cancel. Its punctured expansions suffice to recover a scalar
with the required local orders even when the assigned center values are
arbitrary.
-/

noncomputable section
namespace Schubert.BForm
open Filter Topology

variable {Y : Type*} [TopologicalSpace Y]

/-- The coefficient in the coordinate centered at y, evaluated at t. -/
def coeff (e : Y → OpenPartialHomeomorph Y ℂ) (c : Y → ℂ) (y : Y) (t : ℂ) :=
  c ((e y).symm t) * deriv ((e ((e y).symm t)) ∘ (e y).symm) t

/-- A finite signed order at every point. Punctured expansions allow
any assigned value at a pole. -/
def HasOrder (e : Y → OpenPartialHomeomorph Y ℂ) (c : Y → ℂ) (n : Y → ℤ) : Prop :=
  ∀ y, ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), coeff e c y t = t ^ (n y) * u t

/-- A punctured power expansion of a continuous function also holds at the center. -/
theorem continuous_center {f u : ℂ → ℂ} {n : ℤ} (cf : ContinuousAt f 0)
    (cu : ContinuousAt u 0) (nu : u 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = t ^ n * u t) :
    f 0 = (0 : ℂ) ^ n * u 0 := by
  have pos : 0 ≤ n := by
    by_contra! neg
    have h : ContinuousAt (fun t => t ^ (-n) * f t) 0 :=
      (continuousAt_zpow₀ 0 (-n) (.inr (by omega))).mul cf
    have eq : (0 : ℂ) ^ (-n) * f 0 = u 0 := by
      refine tendsto_nhds_unique_of_eventuallyEq (l:=𝓝[≠] (0 : ℂ))
        (h.tendsto.mono_left nhdsWithin_le_nhds)
        (cu.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [he,eventually_mem_nhdsWithin] with t ht nt
      have ne : t ^ n ≠ 0 := zpow_ne_zero n nt
      rw [ht,zpow_neg,inv_mul_cancel_left₀ ne]
    rw [zero_zpow _ (by omega),zero_mul] at eq
    exact nu eq.symm
  have h : ContinuousAt (fun t => t ^ n * u t) 0 :=
    (continuousAt_zpow₀ 0 n (.inr pos)).mul cu
  exact tendsto_nhds_unique_of_eventuallyEq (cf.tendsto.mono_left nhdsWithin_le_nhds)
    (h.tendsto.mono_left nhdsWithin_le_nhds) he

private theorem continuous_near {A : OpenPartialHomeomorph ℂ Y}
    {f : Y → ℂ} {u : ℂ → ℂ} {n : ℤ} (hA : 0 ∈ A.source) (au : AnalyticAt ℂ u 0)
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f (A t) = t ^ n * u t) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ContinuousAt f (A t) := by
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [A.open_source.mem_nhds hA,au.eventually_analyticAt,
    eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he)] with t ht at' eq nt
  have ct : ContinuousAt (fun s => s ^ n * u s) t :=
    (continuousAt_zpow₀ t n (.inl nt)).mul at'.continuousAt
  have cf : ContinuousAt (f ∘ A) t := by
    apply ct.congr_of_eventuallyEq
    filter_upwards [eq,isOpen_compl_singleton.mem_nhds nt] with s hs ns
    exact hs ns
  change map f (𝓝 (A t)) ≤ 𝓝 (f (A t))
  rw [← A.map_nhds_eq ht,map_map]
  exact cf

variable {e : Y → OpenPartialHomeomorph Y ℂ}

/-- Fill each exceptional center, retaining all values at continuity
points. Locally every nearby point besides the center is such a point. -/
theorem repair_punctured (he : ∀ y, y ∈ (e y).source ∧ e y y = 0)
    (f : Y → ℂ) (n : Y → ℤ)
    (h : ∀ y, ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), f ((e y).symm t) = t ^ n y * u t) :
    ∃ g : Y → ℂ, ∀ y, BVal.LocalOrder g y (n y) := by
  classical
  choose u au nu eq using h
  let g (y : Y) := if ContinuousAt f y then f y else (0 : ℂ) ^ n y * u y 0
  refine ⟨g,fun y => ?_⟩
  have mem : 0 ∈ (e y).symm.source := (he y).2 ▸ (e y).map_source (he y).1
  have at0 : (e y).symm 0 = y := (he y).2 ▸ (e y).left_inv (he y).1
  refine ⟨(e y).symm,_,(e y).symm.open_source,mem,
    (e y).symm.isOpenEmbedding_restrict,at0,u y,au y,nu y,?_⟩
  have near := continuous_near mem (au y) (eq y)
  filter_upwards [eventually_nhdsWithin_iff.mp near,eventually_nhdsWithin_iff.mp (eq y)]
    with t ct et
  by_cases ht : t = 0
  · subst t
    rw [at0]
    unfold g
    split
    next cy =>
      have cf : ContinuousAt (f ∘ (e y).symm) 0 :=
        ContinuousAt.comp (by rwa [at0]) ((e y).symm.continuousAt mem)
      simpa only [Function.comp_apply,at0] using
        continuous_center cf (au y).continuousAt (nu y) (eq y)
    rfl
  rw [show g _ = _ from ite_eq_left (ct ht)]
  exact et ht

variable {c c' : Y → ℂ} {n n' : Y → ℤ}

/-- The derivative used for both coefficients cancels on a punctured
neighborhood. Its nonvanishing follows from the denominator expansion. -/
theorem HasOrder.ratio (hc : HasOrder e c n) (hc' : HasOrder e c' n') (y : Y) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      (c' / c) ((e y).symm t) = t ^ ((n' - n) y) * u t := by
  obtain ⟨u,au,nu,eu⟩ := hc y
  obtain ⟨v,av,nv,ev⟩ := hc' y
  refine ⟨_,av.fun_div au nu,div_ne_zero nv nu,?_⟩
  filter_upwards [eu,ev,(au.continuousAt.eventually_ne nu).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with t hu hv ut nt
  have nz : coeff e c y t ≠ 0 := by rw [hu]; exact mul_ne_zero (zpow_ne_zero _ nt) ut
  rw [Pi.sub_apply,zpow_sub₀ (show t ≠ 0 from nt),div_mul_div_comm,← hv,← hu]
  exact (mul_div_mul_right _ _ (right_ne_zero_of_mul nz)).symm

/-- All meromorphic differentials of finite local orders have the same
degree. A single differential with finite divisor suffices. -/
theorem degree_eq [CompactSpace Y] [T2Space Y]
    (he : ∀ y, y ∈ (e y).source ∧ e y y = 0)
    (hc : HasOrder e c n) (hc' : HasOrder e c' n') (hn : Function.HasFiniteSupport n) :
    Function.HasFiniteSupport n' ∧ (∑ᶠ y, n' y) = ∑ᶠ y, n y := by
  obtain ⟨g,hg⟩ := repair_punctured he (c' / c) (n' - n) (hc.ratio hc')
  have hd := BVal.finite_support hg
  have hn' : Function.HasFiniteSupport n' := by simpa using hd.add hn
  have eq := BVal.degree_zero g (n' - n) hg
  change (∑ᶠ y, (n' y - n y)) = 0 at eq
  rw [finsum_sub_distrib hn' hn] at eq
  exact ⟨hn',sub_eq_zero.mp eq⟩

end Schubert.BForm
