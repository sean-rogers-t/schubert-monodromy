module

public import Schubert.BGenChange
public import Mathlib.Geometry.Manifold.IsManifold.Basic

@[expose] public section

/-!
# A complex atlas on a curve parametrized in the Grassmannian

Local open discs with immersed, normalized analytic frames give a complex
manifold on the original space with its given topology.
-/

noncomputable section
namespace Schubert.BGen
open Set Topology Filter Module
open scoped Classical Manifold ContDiff

variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace Y]

structure Patch (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : Y → Submodule ℂ V) (y : Y) where
  e : OpenPartialHomeomorph Y ℂ
  mem : y ∈ e.source
  zero : e y = 0
  G : ℂ → E →L[ℂ] V
  L : V →L[ℂ] E
  left : ∀ t x, L (G t x) = x
  ag : ∀ t ∈ e.target, AnalyticAt ℂ G t
  ran : ∀ t ∈ e.target, LinearMap.range (G t).toLinearMap = H (e.symm t)
  test : (E →L[ℂ] V) →L[ℂ] ℂ
  live : ∀ t ∈ e.target, deriv (test ∘ G) t ≠ 0

variable {H : Y → Submodule ℂ V} {y z : Y}

theorem Patch.transition (P : Patch E H y) (Q : Patch E H z) :
    ∀ s ∈ (P.e.symm.trans Q.e).source, AnalyticAt ℂ (P.e.symm.trans Q.e) s := by
  let t := P.e.symm.trans Q.e
  intro s hs
  have ok (u : ℂ) (hu : u ∈ t.source) :
      u ∈ P.e.target ∧ P.e.symm u ∈ Q.e.source ∧ t u ∈ Q.e.target :=
    ⟨hu.1,hu.2,Q.e.map_source hu.2⟩
  obtain ⟨sa,_,sb⟩ := ok s hs
  have eq : ∀ᶠ u in 𝓝 s, LinearMap.range (P.G u).toLinearMap =
      LinearMap.range (Q.G (t u)).toLinearMap := by
    filter_upwards [t.open_source.mem_nhds hs] with u hu
    obtain ⟨a,b,c⟩ := ok u hu
    rw [P.ran _ a,Q.ran _ c]
    exact congrArg H (Q.e.left_inv b).symm
  have an := graph_change P.L Q.L P.left Q.left (P.ag _ sa) eq
  exact coordinate_change (u:=Q.test ∘ Q.G) (t.continuousAt hs)
    ((Q.test.analyticAt _).comp (Q.ag _ sb)) (Q.live _ sb)
    ((Q.test.analyticAt _).comp an)

@[instance_reducible] def graphCharts (A : ∀ y, Patch E H y) : ChartedSpace ℂ Y where
  atlas := range fun y => (A y).e
  chartAt y := (A y).e
  mem_chart_source y := (A y).mem
  chart_mem_atlas y := ⟨y,rfl⟩

theorem graphManifold (A : ∀ y, Patch E H y) :
    let := graphCharts A
    IsManifold 𝓘(ℂ, ℂ) ω Y := by
  let := graphCharts A
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨y,rfl⟩ ⟨z,rfl⟩ s hs
  exact ((A y).transition (A z) s hs.1).contDiffAt.contDiffWithinAt

theorem open_chart {U : Set ℂ} (op : IsOpen U) (h : 0 ∈ U) (f : ℂ → Y)
    (emb : IsOpenEmbedding (U.domRestrict f)) :
    ∃ e : OpenPartialHomeomorph Y ℂ, f 0 ∈ e.source ∧ e (f 0) = 0 ∧
      e.target = U ∧ ∀ t ∈ U, e.symm t = f t := by
  let : Nonempty U := ⟨⟨0,h⟩⟩
  let a := emb.toOpenPartialHomeomorph _
  let b := op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  let e := a.symm.trans b
  have ht : e.target = U := by
    rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target]
    simp [a,b,IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
  have hf (t) (ht : t ∈ U) : e.symm t = f t := by
    have he : b.symm t = ⟨t,ht⟩ :=
      op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv _ (x:=⟨t,ht⟩)
    change a (b.symm t) = _
    rw [he]
    rfl
  refine ⟨e,?_,?_,ht,hf⟩
  · rw [← hf _ h]
    exact e.map_target (ht.symm ▸ h)
  rw [← hf _ h]
  exact e.right_inv (ht.symm ▸ h)

omit [FiniteDimensional ℂ E] in
theorem patch_of_graph {f : ℂ → Y} {U : Set ℂ} (op : IsOpen U)
    (h : 0 ∈ U) (emb : IsOpenEmbedding (U.domRestrict f))
    (G : ℂ → E →L[ℂ] V) (L : V →L[ℂ] E)
    (l : ∀ t x, L (G t x) = x) (an : AnalyticAt ℂ G 0)
    (ran : ∀ᶠ t in 𝓝 0, LinearMap.range (G t).toLinearMap = H (f t))
    (live : deriv G 0 ≠ 0) :
    ∃ P : Patch E H (f 0), ∀ᶠ t in 𝓝 0, P.e.symm t = f t := by
  let := FiniteDimensional.completeSpace ℂ V
  obtain ⟨u,hu⟩ := SeparatingDual.exists_ne_zero (R:=ℂ) live
  have au : AnalyticAt ℂ (u ∘ G) 0 := (u.analyticAt _).comp an
  have nu : deriv (u ∘ G) 0 ≠ 0 := by
    rw [(u.hasFDerivAt.comp_hasDerivAt 0 an.differentiableAt.hasDerivAt).deriv]
    exact hu
  have near := (op.mem_nhds h : U ∈ 𝓝 (0 : ℂ))
  obtain ⟨S,sub,os,h0⟩ := mem_nhds_iff.mp
    ((eventually_mem_set.mpr near).and
      (an.eventually_analyticAt.and (ran.and (au.deriv.continuousAt.eventually_ne nu))))
  have sm : S ⊆ U := fun t ht => (sub ht).1
  have is : IsOpenEmbedding (S.domRestrict f) :=
    emb.comp (IsOpenEmbedding.inclusion sm (os.preimage continuous_subtypeVal))
  obtain ⟨e,m,eq,T,A⟩ := open_chart os h0 f is
  exact ⟨⟨e,m,eq,G,L,l,fun t ht => (sub (T ▸ ht)).2.1,
    fun t ht => by rw [A t (T ▸ ht)]; exact (sub (T ▸ ht)).2.2.1,
    u,fun t ht => (sub (T ▸ ht)).2.2.2⟩,eventually_of_mem (os.mem_nhds h0) A⟩

end Schubert.BGen
