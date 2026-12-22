module

public import Schubert.BGenAnalytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

/-! # Analytic comparison of graph parametrizations of a curve

The transition is forced by the underlying solution planes. We prove
the change-of-basis identity on overlaps, then invert one scalar with
nonzero derivative. No smooth atlas on a space of frames is assumed.
-/

noncomputable section
namespace Schubert.BGen
open Set Topology Filter Module
open scoped Classical

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
private theorem recov {G G' : E →L[ℂ] V} (L : V →L[ℂ] E)
    (left : ∀ x, L (G x) = x)
    (eq : LinearMap.range G.toLinearMap = LinearMap.range G'.toLinearMap)
    (x : E) : G (L (G' x)) = G' x := by
  have m : G' x ∈ LinearMap.range G.toLinearMap := eq.symm ▸
    (show G' x ∈ LinearMap.range G'.toLinearMap from ⟨x,rfl⟩)
  obtain ⟨y,hy⟩ := m
  change G y = G' x at hy
  rw [← hy,left]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
private theorem frame_change {G G' : E →L[ℂ] V} (L L' : V →L[ℂ] E)
    (l : ∀ x, L (G x) = x) (l' : ∀ x, L' (G' x) = x)
    (eq : LinearMap.range G.toLinearMap = LinearMap.range G'.toLinearMap) :
    IsUnit (L'.comp G) ∧ G.comp (Ring.inverse (L'.comp G)) = G' := by
  have h : L'.comp G * L.comp G' = 1 := by
    ext x
    change L' (G (L (G' x))) = x
    rw [recov L l eq,l']
  have h' : L.comp G' * L'.comp G = 1 := by
    ext x
    change L (G' (L' (G x))) = x
    rw [recov L' l' eq.symm,l]
  let u : (E →L[ℂ] E)ˣ := ⟨L'.comp G,L.comp G',h,h'⟩
  have inv : Ring.inverse (L'.comp G) = L.comp G' := by
    rw [← one_mul (L.comp G'),← Ring.inverse_mul_cancel _ u.isUnit,mul_assoc]
    change _ = Ring.inverse (L'.comp G) * (L'.comp G * L.comp G')
    rw [h,mul_one]
  refine ⟨u.isUnit,?_⟩
  rw [inv]
  exact ContinuousLinearMap.ext (recov L l eq)

theorem graph_change {G G' : ℂ → E →L[ℂ] V} {f : ℂ → ℂ} {s : ℂ}
    (L L' : V →L[ℂ] E)
    (l : ∀ t x, L (G t x) = x) (l' : ∀ t x, L' (G' t x) = x)
    (A : AnalyticAt ℂ G s)
    (eq : ∀ᶠ t in 𝓝 s, LinearMap.range (G t).toLinearMap =
      LinearMap.range (G' (f t)).toLinearMap) :
    AnalyticAt ℂ (G' ∘ f) s := by
  let := FiniteDimensional.completeSpace ℂ E
  let T (t : ℂ) := L'.comp (G t)
  have ht : AnalyticAt ℂ T s := op_an fun x =>
    (L'.analyticAt _).comp (ev_an A (analyticAt_const (v:=x)))
  have hh := eq.mono fun t he => frame_change L L' (l t) (l' (f t)) he
  have hu : IsUnit (T s) := hh.self_of_nhds.1
  have hi : AnalyticAt ℂ (fun t => Ring.inverse (T t)) s :=
    (analyticAt_inverse (𝕜:=ℂ) hu.unit).comp_of_eq ht rfl
  have hg : AnalyticAt ℂ (fun t => (G t).comp (Ring.inverse (T t))) s :=
    op_an fun x => ev_an (f:=G) (g:=fun t => Ring.inverse (T t) x) A
      (ev_an (f:=fun t => Ring.inverse (T t)) (g:=fun _ => x) hi analyticAt_const)
  exact hg.congr (hh.mono fun _ h => h.2)

/-- Analyticity detected by one local coordinate of an immersed curve. -/
theorem coordinate_change {f u : ℂ → ℂ} {s : ℂ} (cf : ContinuousAt f s)
    (au : AnalyticAt ℂ u (f s)) (ne : deriv u (f s) ≠ 0)
    (h : AnalyticAt ℂ (u ∘ f) s) : AnalyticAt ℂ f s := by
  exact ((au.analyticAt_localInverse ne).comp_of_eq h rfl).congr
    (cf.tendsto.eventually (au.hasStrictDerivAt.eventually_left_inverse ne))

end Schubert.BGen
