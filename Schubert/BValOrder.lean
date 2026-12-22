module

public import Schubert.PenLocalNormal

@[expose] public section

/-!
# Signed orders and nearby powers

A chart is an open embedding from any open neighborhood of zero.
At a pole the scalar has value zero, following the convention for inverse
in a field. For a fixed target value c each source point either has a
power chart over c, or misses every nearby value other than c.
A locally constant germ belongs to the second case, including when
its value is c.
-/

noncomputable section
namespace Schubert.BVal

open Filter Topology

variable {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ} {y : Y} {n : ℤ} {c : ℂ}

/-- Signed order in a local parameter. Values at zeros and poles are both 0. -/
def LocalOrder (f : Y → ℂ) (y : Y) (n : ℤ) : Prop :=
  ∃ (A : ℂ → Y) (U : Set ℂ), IsOpen U ∧ 0 ∈ U ∧ IsOpenEmbedding (U.domRestrict A) ∧
    A 0 = y ∧ ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), f (A z) = z ^ n * u z

theorem LocalOrder.inv (h : LocalOrder f y n) :
    LocalOrder (fun x => (f x)⁻¹) y (-n) := by
  obtain ⟨A,U,op,mem,emb,at0,u,au,nu,eq⟩ := h
  refine ⟨A,U,op,mem,emb,at0,fun z => (u z)⁻¹,au.inv nu,inv_ne_zero nu,?_⟩
  filter_upwards [eq] with z hz
  rw [hz,mul_inv,zpow_neg]

theorem LocalOrder.value (h : LocalOrder f y n) : f y = 0 ↔ n ≠ 0 := by
  obtain ⟨A,_,_,_,_,rfl,u,_,nu,eq⟩ := h
  rw [eq.self_of_nhds]
  by_cases hn : n = 0
  · simp [hn,nu]
  · simp [zero_zpow n hn,hn]

/-- Only these germ properties of the chart are needed for counting. -/
def Param (A : ℂ → Y) (y : Y) : Prop :=
  A 0 = y ∧ map A (𝓝 0) = 𝓝 y ∧ ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn A U

theorem param_of_open {A : ℂ → Y} {U : Set ℂ}
    (op : IsOpen U) (mem : 0 ∈ U) (emb : IsOpenEmbedding (U.domRestrict A)) (at0 : A 0 = y) :
    Param A y := by
  refine ⟨at0,?_,U,op.mem_nhds mem,?_⟩
  · have h := emb.map_nhds_eq ⟨0,mem⟩
    change map (A ∘ Subtype.val) (𝓝 (⟨0,mem⟩ : U)) = 𝓝 (A 0) at h
    rw [← map_map,map_nhds_subtypeVal] at h
    change map A (𝓝[U] 0) = 𝓝 (A 0) at h
    rwa [op.nhdsWithin_eq mem,at0] at h
  · intro z hz w hw e
    exact congrArg Subtype.val (emb.injective (a₁:=⟨z,hz⟩) (a₂:=⟨w,hw⟩) e)

theorem Param.comp {A : ℂ → Y} (h : Param A y)
    {g : ℂ → ℂ} (g0 : g 0 = 0) (ag : AnalyticAt ℂ g 0) (dg : deriv g 0 ≠ 0) :
    Param (A ∘ g) y := by
  obtain ⟨a0,ma,V,hV,inj⟩ := h
  have mg : map g (𝓝 0) = 𝓝 0 := (ag.hasStrictDerivAt.map_nhds_eq dg).trans (congrArg _ g0)
  have tg : Tendsto g (𝓝 0) (𝓝 0) := mg.le
  have left := ag.hasStrictDerivAt.eventually_left_inverse dg
  refine ⟨by simp [g0,a0],by rw [← map_map,mg,ma],_,inter_mem (tg hV) left,?_⟩
  intro z hz w hw e
  exact hz.2.symm.trans ((congrArg _ (inj hz.1 hw.1 e)).trans hw.2)

def Power (f : Y → ℂ) (y : Y) (c : ℂ) (m : ℕ) : Prop :=
  0 < m ∧ ∃ A : ℂ → Y, Param A y ∧ ∀ᶠ z in 𝓝 (0 : ℂ), f (A z) = c + z ^ m

def Away (f : Y → ℂ) (y : Y) (c : ℂ) : Prop :=
  ∃ U ∈ 𝓝 y, ∀ᶠ t in 𝓝[≠] c, ∀ x ∈ U, f x ≠ t

/-- Extract the analytic root while keeping the specified exponent. -/
private theorem root {u : ℂ → ℂ} (au : AnalyticAt ℂ u 0) (nu : u 0 ≠ 0)
    {m : ℕ} (hm : 0 < m) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ b 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 0, b z ^ m = u z := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (u 0) hm
  have na : a ≠ 0 := fun e => nu (ha.symm.trans (by rw [e,zero_pow hm.ne']))
  have ap : AnalyticAt ℂ (fun z : ℂ => z ^ m) a := analyticAt_id.pow m
  have dp : deriv (fun z : ℂ => z ^ m) a ≠ 0 := by
    rw [(hasDerivAt_pow m a).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ na)
  obtain ⟨b,hb,ab,_,eq,_⟩ := PenLocal.inverse_scalar ap dp
  rw [ha] at hb ab eq
  exact ⟨b ∘ u,ab.comp au,by simpa [hb] using na,au.continuousAt.tendsto.eventually eq⟩

theorem power_of_factor {A : ℂ → Y} (hp : Param A y)
    {u : ℂ → ℂ} (au : AnalyticAt ℂ u 0) (nu : u 0 ≠ 0) {m : ℕ} (hm : 0 < m)
    (eq : ∀ᶠ z in 𝓝 (0 : ℂ), f (A z) - c = z ^ m * u z) :
    Power f y c m := by
  obtain ⟨b,ab,nb,hb⟩ := root au nu hm
  have ah : AnalyticAt ℂ (fun z => z * b z) 0 := analyticAt_id.fun_mul ab
  have dh : HasDerivAt (fun z => z * b z) (b 0) 0 := by
    simpa using! (hasDerivAt_id' (0 : ℂ)).mul ab.differentiableAt.hasDerivAt
  obtain ⟨g,g0,ag,dg,gh,_⟩ := PenLocal.inverse_scalar ah (by rw [dh.deriv]; exact nb)
  rw [zero_mul] at g0 ag dg gh
  have tg : Tendsto g (𝓝 0) (𝓝 0) := by simpa [g0] using ag.continuousAt.tendsto
  refine ⟨hm,A ∘ g,hp.comp g0 ag dg,?_⟩
  filter_upwards [tg.eventually eq,tg.eventually hb,gh] with s hs hu hg
  rw [Function.comp_apply,← sub_eq_iff_eq_add',hs,← hu,← mul_pow,hg]

theorem LocalOrder.power (h : LocalOrder f y n) (hn : 0 < n) :
    Power f y 0 n.toNat := by
  obtain ⟨A,U,op,mem,emb,at0,u,au,nu,eq⟩ := h
  refine power_of_factor (param_of_open op mem emb at0) au nu (by omega) ?_
  filter_upwards [eq] with z hz
  rw [hz,sub_zero,← zpow_natCast,Int.toNat_of_nonneg hn.le]

theorem LocalOrder.continuous (h : LocalOrder f y n) (hn : 0 ≤ n) :
    ContinuousAt f y := by
  obtain ⟨A,U,op,mem,emb,at0,u,au,_,eq⟩ := h
  have hp := param_of_open op mem emb at0
  have e : f ∘ A =ᶠ[𝓝 0] fun z => z ^ n.toNat * u z := by
    filter_upwards [eq] with z hz
    rw [Function.comp_apply,hz,← zpow_natCast,Int.toNat_of_nonneg hn]
  have ca : ContinuousAt (f ∘ A) 0 :=
    ((continuousAt_id.pow n.toNat).mul au.continuousAt).congr e.symm
  change map (f ∘ A) (𝓝 0) ≤ 𝓝 (f (A 0)) at ca
  rwa [← map_map,hp.2.1,at0] at ca

theorem away_of_ne (hf : ContinuousAt f y) (hne : f y ≠ c) : Away f y c := by
  obtain ⟨U,V,hU,hV,dis⟩ := t2_separation_nhds hne
  refine ⟨f ⁻¹' U,hf.preimage_mem_nhds hU,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hV] with t ht x hx e
  exact Set.disjoint_left.mp dis hx (e.symm ▸ ht)

/-- The inverse tends to zero at a pole. Use a product to handle c = 0
and c ≠ 0 together, without compactifying the target. -/
theorem LocalOrder.away_negative (h : LocalOrder f y n) (hn : n < 0) :
    Away f y c := by
  have ci := h.inv.continuous (by omega)
  have zero : (f y)⁻¹ = 0 := h.inv.value.mpr (by omega)
  let g (p : Y × ℂ) := (f p.1)⁻¹ * p.2
  have cf : ContinuousAt (fun p : Y × ℂ => (f p.1)⁻¹) (y,c) :=
    ci.comp_of_eq (continuous_fst.continuousAt (x := (y,c))) rfl
  have cg : ContinuousAt g (y,c) :=
    cf.mul (continuous_snd.continuousAt (x := (y,c)))
  have h0 : g (y,c) ≠ 1 := by simp [g,zero]
  have near : ∀ᶠ p in 𝓝 (y,c), g p ≠ 1 := cg.eventually_ne h0
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp near
  have nz : ∀ᶠ t in 𝓝[≠] c, t ≠ 0 := by
    by_cases eq : c = 0
    · subst c
      exact eventually_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds eq)
  refine ⟨U,hU,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hV,nz] with t ht nt x hx e
  have hit : g (x,t) ≠ 1 := sub (show (x,t) ∈ U ×ˢ V from ⟨hx,ht⟩)
  exact hit (by simp [g,e,nt])

/-- A nonconstant analytic germ based over c has some positive local
degree. The other case misses all nearby fibers off c. -/
theorem regular_cases (h : LocalOrder f y 0) (c : ℂ) :
    Away f y c ∨ ∃ m, Power f y c m := by
  by_cases e : f y = c
  · obtain ⟨A,U,op,mem,emb,at0,u,au,_,eq⟩ := h
    have hp := param_of_open op mem emb at0
    have hA : ∀ᶠ z in 𝓝 (0 : ℂ), f (A z) = u z := by simpa using eq
    have an : AnalyticAt ℂ (fun z => u z - c) 0 := au.fun_sub analyticAt_const
    by_cases constant : ∀ᶠ z in 𝓝 (0 : ℂ), u z - c = 0
    · left
      have all : ∀ᶠ x in 𝓝 y, f x = c := by
        rw [← hp.2.1,eventually_map]
        filter_upwards [hA,constant] with z hz hc
        exact hz.trans (sub_eq_zero.mp hc)
      refine ⟨_,all,?_⟩
      filter_upwards [eventually_mem_nhdsWithin] with t ht x hx hit
      exact (show t ≠ c from ht) (hit.symm.trans hx)
    · right
      obtain ⟨m,b,ab,nb,hb⟩ := an.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr constant
      simp only [sub_zero,smul_eq_mul] at hb
      have hm : 0 < m := by
        by_contra! le
        have z := hb.self_of_nhds
        have u0 := hA.self_of_nhds.symm
        rw [at0,e] at u0
        rw [Nat.eq_zero_of_le_zero le,pow_zero,one_mul,u0,sub_self] at z
        exact nb z.symm
      refine ⟨m,power_of_factor hp ab nb hm ?_⟩
      filter_upwards [hA,hb] with z h1 h2
      rw [h1,h2]
  · exact .inl (away_of_ne (h.continuous le_rfl) e)

theorem LocalOrder.at_zero (h : LocalOrder f y n) :
    (n.toNat = 0 ∧ Away f y 0) ∨ Power f y 0 n.toNat := by
  rcases lt_trichotomy n 0 with hn|rfl|hn
  · exact .inl ⟨by omega,h.away_negative hn⟩
  · exact .inl ⟨rfl,away_of_ne (h.continuous le_rfl) (by simp [h.value])⟩
  · exact .inr (h.power hn)

theorem LocalOrder.cases (h : LocalOrder f y n) (c : ℂ) :
    Away f y c ∨ ∃ m, Power f y c m := by
  rcases lt_trichotomy n 0 with hn|rfl|hn
  · exact .inl (h.away_negative hn)
  · exact regular_cases h c
  · by_cases e : c = 0
    · subst c
      exact .inr ⟨_,h.power hn⟩
    · exact .inl (away_of_ne (h.continuous hn.le) ((h.value.mpr hn.ne').symm ▸ Ne.symm e))

end Schubert.BVal

