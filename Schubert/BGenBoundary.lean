module

public import Mathlib.Topology.ExtendFrom
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-! # Extending a lift of an open cube to every boundary point

The boundary may hit branch values or collapse to a single value.
Compactness gives cluster points. A connected slice of the cube cannot
travel between disjoint neighborhoods of the finite limiting fiber.
-/

noncomputable section
namespace Schubert.BGen
open Set Metric Topology Filter

variable {X Y A : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {p : Y → X} {f : A → X} {g : A → Y}

omit [T2Space Y] [CompactSpace Y] [NormedSpace ℝ A] in
theorem cluster_fiber {x : A} (cp : Continuous p) (hf : ContinuousOn f (closedBall 0 1))
    (hg : ∀ a ∈ ball 0 1, p (g a) = f a) (hx : x ∈ closedBall 0 1)
    (y : Y) (hy : MapClusterPt y (𝓝[ball 0 1] x) g) : p y = f x := by
  have hp := hy.continuousAt_comp (cp.continuousAt (x:=y))
  have hh : Tendsto (p ∘ g) (𝓝[ball 0 1] x) (𝓝 (f x)) := by
    apply ((hf x hx).mono ball_subset_closedBall).congr'
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    exact (hg a ha).symm
  exact eq_of_nhds_neBot (hp.clusterPt.mono hh).neBot

/-- Existence and uniqueness of the limit at any point of the closed cube. -/
theorem limit_lift (cp : Continuous p) (fin : ∀ b, (p ⁻¹' {b}).Finite)
    (hf : ContinuousOn f (closedBall 0 1)) (cg : ContinuousOn g (ball 0 1))
    (hg : ∀ a ∈ ball 0 1, p (g a) = f a) (x : A) (hx : x ∈ closedBall 0 1) :
    ∃ y, Tendsto g (𝓝[ball 0 1] x) (𝓝 y) ∧ p y = f x := by
  have mem : x ∈ closure (ball 0 1) := by rwa [closure_ball _ one_ne_zero]
  have := mem_closure_iff_nhdsWithin_neBot.mp mem
  obtain ⟨y,_,hy⟩ := (isCompact_univ (X:=Y)).exists_mapClusterPt
    (f:=𝓝[ball 0 1] x) (u:=g) (by simp)
  have py := cluster_fiber cp hf hg hx y hy
  refine ⟨y,tendsto_nhds_of_unique_mapClusterPt ?_,py⟩
  intro z hz
  by_contra ne
  have pz := cluster_fiber cp hf hg hx z hz
  let W := p ⁻¹' {f x} \ {y}
  have closed : IsClosed W := ((fin (f x)).subset sdiff_subset).isClosed
  obtain ⟨U,V,ou,ov,inU,inV,dis⟩ := normal_separation
    (isClosed_singleton (x:=y)) closed (by simp [W])
  have uy := inU (mem_singleton y)
  have vz := inV (show z ∈ W from ⟨pz,ne⟩)
  have nb : ∀ᶠ b in 𝓝 (f x), ∀ a ∈ p ⁻¹' {b}, a ∈ U ∪ V := by
    apply cp.isClosedMap.eventually_nhds_fiber
    intro a ha
    by_cases h : a = y
    · subst a
      exact (ou.union ov).mem_nhds (Or.inl uy)
    exact (ou.union ov).mem_nhds (Or.inr (inV ⟨ha,h⟩))
  have ev : ∀ᶠ u in 𝓝[ball 0 1] x, g u ∈ U ∪ V := by
    filter_upwards [((hf x hx).mono ball_subset_closedBall).eventually nb,
      eventually_mem_nhdsWithin] with u hu ha
    exact hu (g u) (hg u ha)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp ev
  let S := ball x r ∩ ball (0:A) 1
  have sh : S ∈ 𝓝[ball 0 1] x := by
    unfold S
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds x hr)
  have conn : IsPreconnected (g '' S) :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image g (cg.mono inter_subset_right)
  have ss : g '' S ⊆ U ∪ V := image_subset_iff.mpr sub
  rcases conn.subset_or_subset ou ov dis ss with u|v
  · obtain ⟨t,tv,ts⟩ :=
      ((hz.frequently (p:=fun a => a ∈ V) (ov.mem_nhds vz)).and_eventually sh).exists
    exact Set.disjoint_left.mp dis (u ⟨t,ts,rfl⟩) tv
  obtain ⟨t,tu,ts⟩ :=
    ((hy.frequently (p:=fun a => a ∈ U) (ou.mem_nhds uy)).and_eventually sh).exists
  exact Set.disjoint_left.mp dis tu (v ⟨t,ts,rfl⟩)

theorem lift_closed (cp : Continuous p) (fin : ∀ b, (p ⁻¹' {b}).Finite)
    (hf : ContinuousOn f (closedBall 0 1)) (cg : ContinuousOn g (ball 0 1))
    (hg : ∀ a ∈ ball 0 1, p (g a) = f a) :
    ∃ G : A → Y, ContinuousOn G (closedBall 0 1) ∧ EqOn G g (ball 0 1) ∧
      ∀ a ∈ closedBall 0 1, p (G a) = f a := by
  have cl : closedBall (0:A) 1 ⊆ closure (ball 0 1) := by rw [closure_ball _ one_ne_zero]
  have h := limit_lift cp fin hf cg hg
  refine ⟨extendFrom (ball 0 1) g,continuousOn_extendFrom cl (fun x hx => ?_),
    fun _ => extendFrom_extends cg _,?_⟩
  · obtain ⟨y,hy,_⟩ := h x hx
    exact ⟨y,hy⟩
  intro x hx
  obtain ⟨y,hy,py⟩ := h x hx
  rw [extendFrom_eq (cl hx) hy,py]

end Schubert.BGen
