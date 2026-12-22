module

public import Schubert.BFormChange

@[expose] public section

/-!
# Filling the center values of a differential

The punctured expansion determines the center value of a normalized
coefficient. At a nearby point in a punctured chart the coefficient is
already continuous in its own centered coordinate by the chain rule.
Consequently the simultaneous correction at all centers preserves every
punctured germ and gives the full expansion even at the center.
-/

noncomputable section
namespace Schubert.BForm
open Filter Topology BGen

section
variable {Y : Type*} [TopologicalSpace Y]

/-- The local expansion includes the chart center. Under the field
convention for negative powers, the coefficient at a pole is zero. -/
def ExactOrder (e : Y → OpenPartialHomeomorph Y ℂ) (c : Y → ℂ) (n : Y → ℤ) : Prop :=
  ∀ y, ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℂ), coeff e c y t = t ^ (n y) * u t

theorem ExactOrder.punctured {e : Y → OpenPartialHomeomorph Y ℂ}
    {c : Y → ℂ} {n : Y → ℤ} (h : ExactOrder e c n) : HasOrder e c n := by
  intro y
  obtain ⟨u,au,nu,eq⟩ := h y
  exact ⟨u,au,nu,eq.filter_mono nhdsWithin_le_nhds⟩

end

variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace Y] {H : Y → Submodule ℂ V} (A : ∀ y, Patch E H y)
    {c : Y → ℂ} {n : Y → ℤ}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem coeff_zero (c : Y → ℂ) (y : Y) :
    coeff (fun w => (A w).e) c y 0 = c y := by
  have eq : (A y).e ∘ (A y).e.symm =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [(A y).e.open_target.mem_nhds (zero_mem A y)] with t ht
    exact (A y).e.right_inv ht
  unfold coeff
  rw [center,eq.deriv_eq,deriv_id,mul_one]

/-- Covector transformation at every point of an overlap. -/
theorem coeff_overlap (c : Y → ℂ) (y z : Y) (t : ℂ) (ht : t ∈ (A z).e.target)
    (hy : (A z).e.symm t ∈ (A y).e.source) :
    coeff (fun w => (A w).e) c z t =
      coeff (fun w => (A w).e) c y ((A y).e ((A z).e.symm t)) *
        deriv ((A y).e ∘ (A z).e.symm) t := by
  let w := (A z).e.symm t
  have h := transition_deriv (A z) (A y) (A w) ht hy (A w).mem
  unfold coeff
  rw [(A y).e.left_inv hy,mul_assoc,h]

theorem continuous_recenter (c : Y → ℂ) (y : Y) {t : ℂ} (ht : t ∈ (A y).e.target)
    (cf : ContinuousAt (coeff (fun w => (A w).e) c y) t) :
    ContinuousAt (coeff (fun w => (A w).e) c ((A y).e.symm t)) 0 := by
  let z := (A y).e.symm t
  let φ := (A y).e ∘ (A z).e.symm
  have mem : 0 ∈ ((A z).e.symm.trans (A y).e).source := by
    refine ⟨zero_mem A z,?_⟩
    change (A z).e.symm 0 ∈ (A y).e.source
    rw [center]
    exact (A y).e.map_target ht
  have a : AnalyticAt ℂ φ 0 := (A z).transition (A y) 0 mem
  have eq : φ 0 = t := by
    change (A y).e ((A z).e.symm 0) = t
    rw [center]
    exact (A y).e.right_inv ht
  have cy : ContinuousAt (coeff (fun w => (A w).e) c y) (φ 0) := by rwa [eq]
  apply ((cy.comp a.continuousAt).mul a.deriv.continuousAt).congr_of_eventuallyEq
  filter_upwards [((A z).e.symm.trans (A y).e).open_source.mem_nhds mem] with u hu
  exact coeff_overlap A c y z u hu.1 hu.2

/-- Repair all center values simultaneously. Away from the center of
any chart the correction is eventually the identity. -/
theorem repair_order (h : HasOrder (fun y => (A y).e) c n) :
    ∃ c' : Y → ℂ, ExactOrder (fun y => (A y).e) c' n ∧
      ∀ y, ∀ᶠ t in 𝓝[≠] (0 : ℂ), c' ((A y).e.symm t) = c ((A y).e.symm t) := by
  choose u au nu eq using h
  let c' (y : Y) := (0 : ℂ) ^ n y * u y 0
  have agree (y : Y) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), c' ((A y).e.symm t) = c ((A y).e.symm t) := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [(A y).e.open_target.mem_nhds (zero_mem A y),(au y).eventually_analyticAt,
      eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp (eq y))] with t ht at' et nt
    have ct : ContinuousAt (fun s => s ^ n y * u y s) t :=
      (continuousAt_zpow₀ t (n y) (.inl nt)).mul at'.continuousAt
    have cf : ContinuousAt (coeff (fun w => (A w).e) c y) t := by
      apply ct.congr_of_eventuallyEq
      filter_upwards [et,isOpen_compl_singleton.mem_nhds nt] with s hs ns
      exact hs ns
    let z := (A y).e.symm t
    have hz := continuous_center (continuous_recenter A c y ht cf)
      (au z).continuousAt (nu z) (eq z)
    rw [coeff_zero] at hz
    exact hz.symm
  refine ⟨c',fun y => ⟨u y,au y,nu y,?_⟩,agree⟩
  filter_upwards [eventually_nhdsWithin_iff.mp (agree y),
    eventually_nhdsWithin_iff.mp (eq y)] with t ht et
  by_cases nt : t = 0
  · subst t
    exact coeff_zero A c' y
  rw [← et nt]
  unfold coeff
  rw [ht nt]

theorem exact_of_order (h : HasOrder (fun y => (A y).e) c n) :
    ∃ c' : Y → ℂ, ExactOrder (fun y => (A y).e) c' n := by
  obtain ⟨c',h',_⟩ := repair_order A h
  exact ⟨c',h'⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem ExactOrder.value (h : ExactOrder (fun y => (A y).e) c n) (y : Y) :
    c y = 0 ↔ n y ≠ 0 := by
  obtain ⟨u,_,nu,eq⟩ := h y
  rw [← coeff_zero A c y,eq.self_of_nhds]
  by_cases hn : n y = 0
  · simp [hn,nu]
  simp [zero_zpow _ hn,hn]

/-- The chart change of a normalized differential remains normalized
at every center with its original signed orders. -/
theorem change_exact (B : ∀ y, Patch E H y)
    (h : ExactOrder (fun y => (A y).e) c n) :
    ExactOrder (fun y => (B y).e) (rescale A B c) n := by
  intro y
  obtain ⟨u,au,nu,eq⟩ := h y
  let φ := (A y).e ∘ (B y).e.symm
  have mem : (B y).e.symm 0 ∈ (A y).e.source := by
    rw [center]
    exact (A y).mem
  have a : AnalyticAt ℂ φ 0 := (B y).transition (A y) 0 ⟨zero_mem B y,mem⟩
  have z : φ 0 = 0 := by
    change (A y).e ((B y).e.symm 0) = 0
    rw [center,(A y).zero]
  have d : deriv φ 0 ≠ 0 := transition_ne (B y) (A y) (zero_mem B y) mem
  have nd : dslope φ 0 0 ≠ 0 := by rwa [dslope_same]
  have factor (t : ℂ) : φ t = t * dslope φ 0 t := by
    simpa only [z,sub_zero,smul_eq_mul] using (sub_smul_dslope φ 0 t).symm
  refine ⟨fun t => dslope φ 0 t ^ n y * u (φ t) * deriv φ t,
    (((a.dslope 0).fun_zpow nd).fun_mul (au.comp_of_eq a z)).fun_mul a.deriv,
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ nd) (z.symm ▸ nu)) d,?_⟩
  have ht : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [z] using a.continuousAt.tendsto
  filter_upwards [change_coeff A B c y,ht.eventually eq] with t hc he
  rw [hc]
  change coeff (fun w => (A w).e) c y (φ t) * deriv φ t = _
  rw [he,show φ t ^ n y = t ^ n y * dslope φ 0 t ^ n y by rw [factor,mul_zpow]]
  simp only [mul_assoc]

end Schubert.BForm
