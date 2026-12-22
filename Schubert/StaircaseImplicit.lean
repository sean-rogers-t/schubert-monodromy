module

public import Schubert.StaircaseLift

@[expose] public section

/-!
# Implicit equations specializing to the identity
-/

noncomputable section
namespace Schubert.Staircase

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {F : ℂ × E → E} {x : E}

theorem implicit_equations (sm : ContDiffAt ℂ 1 F (0,x))
    (start : ∀ᶠ y in 𝓝 x, F (0,y) = y) :
    (∃ U ∈ 𝓝 (0,x), Set.InjOn (fun p : ℂ × E => (p.1,F p)) U) ∧
    (∃ y : ℂ → E, Tendsto y (𝓝 0) (𝓝 x) ∧ ∀ᶠ t in 𝓝 0, F (t,y t) = x) := by
  let a : ℂ × E := (0,x)
  let f : ℂ × E → ℂ × E := fun p => (p.1,F p)
  have fa : f a = a := Prod.ext rfl start.self_of_nhds
  have cf : ContDiffAt ℂ 1 f a := contDiffAt_fst.prodMk sm
  let d := fderiv ℂ f a
  have df : HasFDerivAt f d a := (cf.differentiableAt one_ne_zero).hasFDerivAt
  let l := ContinuousLinearMap.inr ℂ ℂ E
  let p := ContinuousLinearMap.fst ℂ ℂ E
  have left : p.comp d = p := (p.hasFDerivAt.comp a df).unique p.hasFDerivAt
  have right : d.comp l = l := by
    have eq : f ∘ l =ᶠ[𝓝 x] ⇑l := start.mono fun y hy => Prod.ext rfl hy
    exact (df.comp x l.hasFDerivAt).unique (l.hasFDerivAt.congr_of_eventuallyEq eq)
  have inj : Function.Injective d := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨z,v⟩ hh
    have ez : z = 0 := (DFunLike.congr_fun left (z,v)).symm.trans
      (by rw [ContinuousLinearMap.comp_apply,hh,map_zero])
    subst z
    exact (DFunLike.congr_fun right v).symm.trans hh
  let e := (LinearEquiv.ofBijective d.toLinearMap
    (LinearMap.injective_iff_surjective.mp inj |> fun surj => ⟨inj,surj⟩)).toContinuousLinearEquiv
  have he : HasFDerivAt f (e : (ℂ × E) →L[ℂ] ℂ × E) a := df
  let g := cf.toOpenPartialHomeomorph f he one_ne_zero
  have ha : a ∈ g.source := cf.mem_toOpenPartialHomeomorph_source he one_ne_zero
  have ga : g a = a := fa
  have hb : a ∈ g.target := ga ▸ g.map_source ha
  have ih : g.symm a = a := by nth_rw 1 [← ga]; exact g.left_inv ha
  have ct : Tendsto (fun t : ℂ => (t,x)) (𝓝 0) (𝓝 a) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have tr : Tendsto g.symm (𝓝 a) (𝓝 a) := by
    simpa only [ih] using (g.symm.continuousAt hb).tendsto
  refine ⟨⟨g.source,g.open_source.mem_nhds ha,g.injOn⟩,
    fun t => (g.symm (t,x)).2, (continuous_snd.tendsto a).comp (tr.comp ct),?_⟩
  filter_upwards [ct.eventually (g.open_target.eventually_mem hb)] with t ht
  have hz : f (g.symm (t,x)) = (t,x) := g.right_inv ht
  have ht' : (g.symm (t,x)).1 = t := congrArg Prod.fst hz
  have eq : (t,(g.symm (t,x)).2) = g.symm (t,x) := Prod.ext ht'.symm rfl
  exact (congrArg F eq).trans (congrArg Prod.snd hz)

end Schubert.Staircase
