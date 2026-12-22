module

public import Schubert.PenLocalIFT
public import Schubert.AnalyticInverse

@[expose] public section

/-! # A complex local coordinate at a critical member of a pencil

The coordinate is linear in the entries of the marked lift. Both the
lift and the displacement along the pencil depend analytically on this
coordinate. Every nearby lift on the pencil occurs in the chart.
-/

noncomputable section
namespace Schubert.PenLocal
open Filter Module FrameMap Analytic MvPolynomial
open scoped Topology ContDiff

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem analytic_coord : ContDiff ℂ ω (coord (α := α) (β := β) (a := a)) := by
  have poly (P : MvPolynomial (SrcIdx α β a) ℂ) :
      ContDiff ℂ ω (fun u : Src α β a => aeval u P) := by
    induction P using MvPolynomial.induction_on with
    | C c => simp only [aeval_C]; exact contDiff_const
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul,aeval_X]
      exact hp.mul (contDiff_apply ℂ (fun _ : SrcIdx α β a => ℂ) i)
  apply contDiff_pi.mpr
  intro i
  simp only [coord_eval]
  exact poly _

variable (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (z : SFrame ℂ α β a) (V : TargetSpace α β a)
    (miss : V ∉ LinearMap.range (differential z))
    (aug : ∀ u, ∃ (w : SFrame ℂ α β a) (s : ℂ), differential z w = u + s • V)

include cap total miss aug

/-- A two-sided analytic parametrization, in linear coordinates. -/
theorem curve_chart :
    ∃ (Z : ℂ → SFrame ℂ α β a) (f : ℂ → ℂ) (L : SFrame ℂ α β a →L[ℂ] ℂ),
      Z 0 = z ∧ f 0 = 0 ∧ AnalyticAt ℂ (fun s => sEquiv (a := a) (Z s)) 0 ∧
      AnalyticAt ℂ f 0 ∧ deriv f 0 = 0 ∧
      (∀ᶠ s in 𝓝 0, forget (Z s) = forget z + f s • V ∧ L (Z s) - L z = s) ∧
      (∀ᶠ w in 𝓝 (z,(0 : ℂ)), forget w.1 = forget z + w.2 • V →
        (Z (L w.1 - L z),f (L w.1 - L z)) = w) := by
  classical
  let S : SFrame ℂ α β a ≃L[ℂ] Src α β a := (sEquiv (a := a)).toContinuousLinearEquiv
  let T : TargetSpace α β a ≃L[ℂ] Tgt α β a := (tEquiv (a := a)).toContinuousLinearEquiv
  let D := fderiv ℂ (coord (α := α) (β := β) (a := a)) (S z)
  have atz : HasFDerivAt coord D (S z) :=
    (smooth_coord.differentiable one_ne_zero _).hasFDerivAt
  have der (w : SFrame ℂ α β a) : D (S w) = T (differential z w) := analytic_diff z w
  have ne (w : Src α β a) : D w ≠ T V := by
    obtain ⟨w,rfl⟩ := S.surjective w
    rw [der]
    exact fun he => miss ⟨w,T.injective he⟩
  have sur (u : Tgt α β a) : ∃ (w : Src α β a) (s : ℂ), D w = u + s • T V := by
    obtain ⟨u,rfl⟩ := T.surjective u
    obtain ⟨w,s,hw⟩ := aug u
    exact ⟨S w,s,by rw [der,hw,map_add,map_smul]⟩
  have dim : finrank ℂ (Src α β a) = finrank ℂ (Tgt α β a) := by
    obtain ⟨e⟩ := Augmented.exists_equiv a cap total
    rw [finrank_pi,finrank_pi]
    exact (sizes_eq e).symm
  obtain ⟨W,f,L,hw,hf,aw,af,zero,right,left⟩ :=
    local_curve atz analytic_coord (T V) dim ne sur
  let Z : ℂ → SFrame ℂ α β a := S.symm ∘ W
  have hz (s : ℂ) : S (Z s) = W s := S.apply_symm_apply _
  have hc (w : SFrame ℂ α β a) : coord (S w) = T (forget w) := by
    change values ((sEquiv (a := a)).symm (sEquiv (a := a) w)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨Z,f,L.comp S.toContinuousLinearMap, S.injective ((hz 0).trans hw),hf,?_,af,zero,?_,?_⟩
  · change AnalyticAt ℂ (fun s => S (Z s)) 0
    rwa [funext hz]
  · filter_upwards [right] with s hs
    refine ⟨T.injective ?_,?_⟩
    · rw [map_add,map_smul,← hc,← hc,hz,hs.1]
    · change L (S (Z s)) - L (S z) = s
      rw [hz,hs.2]
  · have tn : Tendsto (fun w : SFrame ℂ α β a × ℂ => (S w.1,w.2)) (𝓝 (z,0)) (𝓝 (S z,0)) :=
      ((S.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
    filter_upwards [tn.eventually left] with w h he
    have eq := h (show coord (S w.1) = coord (S z) + w.2 • T V by rw [hc,hc,he,map_add,map_smul])
    have es := congrArg Prod.snd eq
    have et := congrArg Prod.fst eq
    refine Prod.ext (S.injective ?_) es
    change S (Z (L (S w.1) - L (S z))) = _
    rw [hz]
    exact et

/-- A local lift that can be composed with paths on the parameter disk. -/
theorem curve :
    ∃ (Z : ℂ → SFrame ℂ α β a) (f : ℂ → ℂ),
      Z 0 = z ∧ f 0 = 0 ∧ ContinuousAt Z 0 ∧ AnalyticAt ℂ f 0 ∧ deriv f 0 = 0 ∧
      (∀ᶠ s in 𝓝 0, forget (Z s) = forget z + f s • V) ∧
      ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn (fun s => (Z s,f s)) U ∧ ContinuousOn Z U ∧ ContinuousOn f U := by
  obtain ⟨Z,f,L,hz,hf,az,af,zero,right,_⟩ := curve_chart cap total z V miss aug
  let S : SFrame ℂ α β a ≃L[ℂ] Src α β a := (sEquiv (a := a)).toContinuousLinearEquiv
  have cz : ∀ᶠ s in 𝓝 0, ContinuousAt Z s := by
    filter_upwards [az.eventually_continuousAt] with s hs
    have h : ContinuousAt (fun t => S (Z t)) s := hs
    simpa [Function.comp_def] using S.symm.continuous.continuousAt.comp h
  refine ⟨Z,f,hz,hf,cz.self_of_nhds,af,zero,right.mono (fun _ h => h.1),
    _,(right.and (cz.and af.eventually_continuousAt)),?_,?_,?_⟩
  · intro s hs t ht e
    exact hs.1.2.symm.trans ((congrArg (fun x => L x - L z) (congrArg Prod.fst e)).trans ht.1.2)
  · exact fun _ h => h.2.1.continuousWithinAt
  · exact fun _ h => h.2.2.continuousWithinAt

end Schubert.PenLocal
