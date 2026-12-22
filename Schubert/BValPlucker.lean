module

public import Schubert.BValPlDet
public import Schubert.BGenAnalytic
public import Schubert.Incidence
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# A transverse Plücker cut in the graph and quotient frames

The kernel lines in the two determinants come from the same vector
of the intersection H ∩ T. Differentiating Q(t) G(t) = 0 gives the
opposite signs of the two normal velocities. Nonvanishing modulo
H + T yields order one in both determinants.
-/

noncomputable section
namespace Schubert.BVal

open Filter Topology Module
open scoped Classical

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
private theorem no_meet {I : E →ₗ[ℂ] V} {J : V →ₗ[ℂ] E} {H T : Submodule ℂ V}
    (hi : Function.Injective I) (ri : LinearMap.range I = H) (kj : LinearMap.ker J = T)
    (miss : ¬ Meets H T) : Function.Injective (J.comp I) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hit : I z ∈ T := kj ▸ LinearMap.mem_ker.mpr (show J (I z) = 0 from hz)
  have inside : I z ∈ H := ri ▸ (show I z ∈ LinearMap.range I from ⟨z,rfl⟩)
  by_contra ne
  exact miss ⟨I z,hit,inside,fun e => ne (hi (e.trans (map_zero I).symm))⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
private theorem line_kernel {I : E →ₗ[ℂ] V} {J : V →ₗ[ℂ] E} {H T : Submodule ℂ V}
    (hi : Function.Injective I) (ri : LinearMap.range I = H) (kj : LinearMap.ker J = T)
    (line : finrank ℂ (H ⊓ T : Submodule ℂ V) = 1)
    {x : E} (nx : x ≠ 0) (hx : I x ∈ T) :
    ∀ z, (J.comp I) z = 0 → ∃ c : ℂ, c • x = z := by
  have inside (z) : I z ∈ H := ri ▸ (show I z ∈ LinearMap.range I from ⟨z,rfl⟩)
  have ne : I x ≠ 0 := fun e => nx (hi (e.trans (map_zero I).symm))
  intro z hz
  have hit : I z ∈ T := kj ▸ LinearMap.mem_ker.mpr (show J (I z) = 0 from hz)
  obtain ⟨c,hc⟩ := BGen.normal_eq (S:=H ⊓ T) ⟨inside x,hx⟩ ne line (I z) ⟨inside z,hit⟩
  exact ⟨c,hi (by rw [map_smul,hc])⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
private theorem normal_outside {I : E →ₗ[ℂ] V} {J : V →ₗ[ℂ] E} {H T : Submodule ℂ V}
    (ri : LinearMap.range I = H) (kj : LinearMap.ker J = T) {v : V} (hv : v ∉ H ⊔ T) :
    J v ∉ LinearMap.range (J.comp I) := by
  rintro ⟨z,hz⟩
  have inside : I z ∈ H := ri ▸ (show I z ∈ LinearMap.range I from ⟨z,rfl⟩)
  have rem : v - I z ∈ T := by
    rw [← kj,LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr hz.symm
  exact hv (Submodule.mem_sup.mpr ⟨I z,inside,_,rem,add_sub_cancel _ _⟩)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem deriv_apply {G : ℂ → E →L[ℂ] V} (ag : AnalyticAt ℂ G 0) (x : E) :
    HasDerivAt (fun t => G t x) ((deriv G 0) x) 0 := by
  simpa only [map_zero,add_zero] using
    ag.differentiableAt.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℂ) x)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ V] in
theorem quotient_velocity {G : ℂ → E →L[ℂ] V} {Q : ℂ → V →L[ℂ] F}
    (ag : AnalyticAt ℂ G 0) (aq : AnalyticAt ℂ Q 0)
    (kq : ∀ᶠ t in 𝓝 0, LinearMap.ker (Q t).toLinearMap = LinearMap.range (G t).toLinearMap)
    (x : E) : (deriv Q 0) (G 0 x) = -Q 0 ((deriv G 0) x) := by
  have eq : (fun t => Q t (G t x)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [kq] with t ht
    apply (LinearMap.mem_ker (f := (Q t).toLinearMap)).mp
    rw [ht]
    exact ⟨x,rfl⟩
  have dh := aq.differentiableAt.hasDerivAt.clm_apply (deriv_apply ag x)
  exact eq_neg_of_add_eq_zero_left (dh.unique ((hasDerivAt_const (0 : ℂ) (0 : F)).congr_of_eventuallyEq eq))

theorem plucker (G : ℂ → E →L[ℂ] V) (Q : ℂ → V →L[ℂ] F)
    (H T : Submodule ℂ V) (τ : F →ₗ[ℂ] V) (ρ : V →ₗ[ℂ] E)
    (ag : AnalyticAt ℂ G 0) (aq : AnalyticAt ℂ Q 0)
    (ig : Function.Injective (G 0)) (rg : LinearMap.range (G 0).toLinearMap = H)
    (kq : ∀ᶠ t in 𝓝 0, LinearMap.ker (Q t).toLinearMap = LinearMap.range (G t).toLinearMap)
    (it : Function.Injective τ) (rt : LinearMap.range τ = T) (kr : LinearMap.ker ρ = T)
    (trans : Meets H T → finrank ℂ (H ⊓ T : Submodule ℂ V) = 1 ∧
      ∃ x, x ≠ 0 ∧ G 0 x ∈ T ∧ (deriv G 0) x ∉ H ⊔ T) :
    UnitOrder (fun t => LinearMap.det ((Q t).toLinearMap.comp τ)) (if Meets H T then 1 else 0) ∧
    UnitOrder (fun t => LinearMap.det (ρ.comp (G t).toLinearMap)) (if Meets H T then 1 else 0) := by
  let A (t : ℂ) := (Q t).toLinearMap.comp τ
  let B (t : ℂ) := ρ.comp (G t).toLinearMap
  have aa (y) : AnalyticAt ℂ (fun t => A t y) 0 :=
    BGen.ev_an aq (analyticAt_const (v := τ y))
  have ab (x) : AnalyticAt ℂ (fun t => B t x) 0 :=
    (ρ.toContinuousLinearMap.analyticAt _).comp (BGen.ev_an ag (analyticAt_const (v := x)))
  have kh := kq.self_of_nhds.trans rg
  by_cases meet : Meets H T
  · rw [ite_eq_left meet]
    obtain ⟨line,x,nx,hx,out⟩ := trans meet
    have hit : G 0 x ∈ H := rg ▸ (show G 0 x ∈ LinearMap.range (G 0).toLinearMap from ⟨x,rfl⟩)
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp (rt.symm ▸ hx : G 0 x ∈ LinearMap.range τ)
    have ny : y ≠ 0 := by
      intro e
      rw [e,map_zero] at hy
      exact nx (ig (hy.symm.trans (map_zero _).symm))
    have ht : τ y ∈ H := hy.symm ▸ hit
    have line' : finrank ℂ (T ⊓ H : Submodule ℂ V) = 1 := by rw [inf_comm,line]
    constructor
    · refine det_order_one A aa y ny (show τ y ∈ LinearMap.ker (Q 0).toLinearMap from kh.symm ▸ ht)
        (line_kernel it rt kh line' ny ht) ?_
      change deriv (fun t => Q t (τ y)) 0 ∉ LinearMap.range ((Q 0).toLinearMap.comp τ)
      rw [(deriv_apply aq _).deriv,hy,quotient_velocity ag aq kq,Submodule.neg_mem_iff]
      exact normal_outside rt kh (by rw [sup_comm]; exact out)
    · refine det_order_one B ab x nx (show G 0 x ∈ LinearMap.ker ρ from kr.symm ▸ hx)
        (line_kernel ig rg kr line nx hx) ?_
      have d : HasDerivAt (fun t => B t x) (ρ ((deriv G 0) x)) 0 :=
        ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (deriv_apply ag x)
      rw [d.deriv]
      exact normal_outside rg kr out
  · rw [ite_eq_right meet]
    have miss : ¬ Meets T H := by
      rintro ⟨x,h,t,n⟩
      exact meet ⟨x,t,h,n⟩
    exact ⟨det_order_zero A aa (no_meet it rt kh miss),det_order_zero B ab (no_meet ig rg kr meet)⟩

end Schubert.BVal

