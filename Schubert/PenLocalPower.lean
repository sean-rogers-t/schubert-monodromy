module

public import Schubert.PenLocal
public import Schubert.PenLocalNormal

@[expose] public section

/-! # Power coordinates on the entire local incidence curve

Finiteness of the central fiber precludes a constant analytic germ.
Take a root of the analytic unit in the projection coordinate and
retain the inverse change of variable. The resulting coordinate
describes all nearby lifts in this chart.
-/

noncomputable section
namespace Schubert.PenLocal
open Filter FrameMap Analytic
open scoped Topology

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

omit [Fintype ι] in
theorem nonconstant (z : SFrame ℂ α β a) (V : TargetSpace α β a)
    (finite : Finite {w : SFrame ℂ α β a // forget w = forget z})
    (Z : ℂ → SFrame ℂ α β a) (f : ℂ → ℂ) (L : SFrame ℂ α β a →L[ℂ] ℂ)
    (hf : f 0 = 0)
    (eq : ∀ᶠ s in 𝓝 0, forget (Z s) = forget z + f s • V ∧ L (Z s) - L z = s) :
    ¬ ∀ᶠ s in 𝓝 0, f s = f 0 := by
  intro h
  let u := fun w : {w : SFrame ℂ α β a // forget w = forget z} => L w.val - L z
  have hU : Set.range u ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [eq,h] with s hs he
    have hz : forget (Z s) = forget z := by rw [hs.1,he,hf,zero_smul,add_zero]
    exact ⟨⟨Z s,hz⟩,hs.2⟩
  exact infinite_of_mem_nhds 0 hU (Set.finite_range u)

variable (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (z : SFrame ℂ α β a) (V : TargetSpace α β a)
    (miss : V ∉ LinearMap.range (differential z))
    (aug : ∀ u, ∃ (w : SFrame ℂ α β a) (s : ℂ), differential z w = u + s • V)
    (finite : Finite {w : SFrame ℂ α β a // forget w = forget z})

include cap total miss aug finite

/-- A local power parametrization with an analytic inverse coordinate
defined on the ambient source chart. -/
theorem power_chart :
    ∃ (n : ℕ) (Z : ℂ → SFrame ℂ α β a) (u : SFrame ℂ α β a → ℂ),
      2 ≤ n ∧ Z 0 = z ∧ u z = 0 ∧
      AnalyticAt ℂ (fun s => sEquiv (a := a) (Z s)) 0 ∧
      AnalyticAt ℂ (fun y : Src α β a => u ((sEquiv (a := a)).symm y)) (sEquiv (a := a) z) ∧
      ContinuousAt u z ∧
      (∀ᶠ s in 𝓝 0, ContinuousAt Z s ∧ forget (Z s) = forget z + s ^ n • V ∧ u (Z s) = s) ∧
      (∀ᶠ w in 𝓝 (z,(0 : ℂ)), forget w.1 = forget z + w.2 • V →
        (Z (u w.1),u w.1 ^ n) = w) := by
  obtain ⟨W,f,L,hw,hf,aw,af,zero,right,left⟩ := curve_chart cap total z V miss aug
  obtain ⟨n,hn,g,hg,ag,dg,pow⟩ := normal_form af zero (nonconstant z V finite W f L hf right)
  obtain ⟨h,hh,ah,_,gh,hg'⟩ := inverse_scalar ag dg
  rw [hg] at hh ah gh
  let Z := W ∘ g
  let u : SFrame ℂ α β a → ℂ := fun w => h (L w - L z)
  let S : SFrame ℂ α β a ≃L[ℂ] Src α β a := (sEquiv (a := a)).toContinuousLinearEquiv
  have az : AnalyticAt ℂ (fun s => S (Z s)) 0 := aw.comp_of_eq ag hg
  have cz : ∀ᶠ s in 𝓝 0, ContinuousAt Z s := by
    filter_upwards [az.eventually_continuousAt] with s hs
    simpa [Function.comp_def] using S.symm.continuous.continuousAt.comp hs
  have tg : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hg] using ag.continuousAt.tendsto
  refine ⟨n,Z,u,hn,by simp [Z,hg,hw],by simp [u,hh],az,?_,?_,?_,?_⟩
  · have al : AnalyticAt ℂ (fun y => L (S.symm y) - L z) (S z) :=
      ((L.comp S.symm.toContinuousLinearMap).analyticAt _).fun_sub analyticAt_const
    exact ah.comp_of_eq al (by simp)
  · have ct : ContinuousAt (fun w => L w - L z) z :=
      L.continuous.continuousAt.sub continuousAt_const
    exact ah.continuousAt.comp_of_eq ct (sub_self _)
  · filter_upwards [cz,tg.eventually right,pow,hg'] with s cs hs ep inv
    refine ⟨cs,?_,?_⟩
    · change forget (W (g s)) = _
      rw [hs.1,ep,hf,zero_add]
    · change h (L (W (g s)) - L z) = _
      rw [hs.2,inv]
  · let t := fun w : SFrame ℂ α β a × ℂ => L w.1 - L z
    have tt : Tendsto t (𝓝 (z,0)) (𝓝 0) := by
      have ht : Continuous t := (L.continuous.comp continuous_fst).sub continuous_const
      simpa [t] using ht.continuousAt (x := (z,0)).tendsto
    have th : Tendsto h (𝓝 0) (𝓝 0) := by simpa only [hh] using ah.continuousAt.tendsto
    filter_upwards [left,tt.eventually gh,(th.comp tt).eventually pow] with w hw h₁ h₂
    intro eq
    change (W (g (h (t w))),h (t w) ^ n) = w
    change f (g (h (t w))) = f 0 + h (t w) ^ n at h₂
    rw [hf,zero_add] at h₂
    rw [← h₂,h₁]
    exact hw eq

/-- Parametrize the ramified lift by a power, injectively as a pair
of scalar and marked frame. -/
theorem power :
    ∃ (n : ℕ) (Z : ℂ → SFrame ℂ α β a),
      2 ≤ n ∧ Z 0 = z ∧ AnalyticAt ℂ (fun s => sEquiv (a := a) (Z s)) 0 ∧
      (∀ᶠ s in 𝓝 0, ContinuousAt Z s ∧ forget (Z s) = forget z + s ^ n • V) ∧
      ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn (fun s => (s ^ n,Z s)) U := by
  obtain ⟨n,Z,u,hn,hz,_,az,_,_,right,_⟩ := power_chart cap total z V miss aug finite
  refine ⟨n,Z,hn,hz,az,right.mono (fun _ h => ⟨h.1,h.2.1⟩),_,right,?_⟩
  intro s hs t ht e
  exact hs.2.2.symm.trans ((congrArg u (congrArg Prod.snd e)).trans ht.2.2)

end Schubert.PenLocal
