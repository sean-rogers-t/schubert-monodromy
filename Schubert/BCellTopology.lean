module

public import Schubert.BCellBasic
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section

/-! # Attaching maps and the quotient topology for a finite surface decomposition -/

noncomputable section
namespace Schubert.BCell
open Metric Set Topology Filter
variable {X V E F : Type} [TopologicalSpace X]

/-- An interior singleton fiber suffices for the embedding condition.
Boundary identifications are unrestricted. -/
theorem embedding_of_closedBall [T2Space X] {A : Type} [MetricSpace A] [Zero A]
    [ProperSpace A] {f : A → X} (hc : ContinuousOn f (closedBall 0 1))
    (hi : ∀ x ∈ ball 0 1, ∀ y ∈ closedBall 0 1, f x = f y → x = y) :
    IsEmbedding ((ball 0 1).domRestrict f) := by
  let g := (closedBall 0 1).domRestrict f
  let i : ↥(ball (0 : A) 1) → ↥(closedBall (0 : A) 1) := inclusion ball_subset_closedBall
  have hg : Continuous g := hc.domRestrict
  have he : IsEmbedding i := IsEmbedding.inclusion _
  refine IsEmbedding.mk' (g ∘ i) (fun x y h => Subtype.ext
    (hi x x.property y (ball_subset_closedBall y.property) h)) ?_
  intro x
  refine le_antisymm ?_ ((hg.comp he.continuous).continuousAt.tendsto.le_comap)
  have hf : g ⁻¹' {g (i x)} = {i x} := by
    ext y
    constructor
    · intro hy
      exact Subtype.ext (hi x x.property y y.property (Eq.symm hy)).symm
    · rintro (h : y = i x)
      exact congrArg g h
  have hm := hg.isClosedMap.comap_nhds_le (y := g (i x))
  rw [hf, nhdsSet_singleton] at hm
  rw [he.isInducing.nhds_eq_comap x, ← comap_comap]
  exact comap_mono hm

namespace Cells

/-- A disjoint union of closed cubes in dimensions zero, one and two. -/
abbrev Blocks (V E F : Type) :=
  (Σ _ : V, Unit) ⊕ (Σ _ : E, ↥(closedBall (0 : ℝ) 1)) ⊕
    (Σ _ : F, ↥(closedBall (0 : ℝ × ℝ) 1))

variable (C : Cells X V E F)

def assemble : Blocks V E F → X
  | .inl v => C.vertex v.1
  | .inr (.inl p) => C.edge p.1 p.2
  | .inr (.inr p) => C.face p.1 p.2

theorem continuous_assemble : Continuous C.assemble := by
  refine continuous_sum_dom.mpr ⟨continuous_sigma_iff.mpr (fun v => continuous_const (y := C.vertex v)),
    continuous_sum_dom.mpr ⟨continuous_sigma_iff.mpr ?_,continuous_sigma_iff.mpr ?_⟩⟩
  · exact fun j => (C.edge_cont j).domRestrict
  · exact fun j => (C.face_cont j).domRestrict

theorem surjective_assemble : Function.Surjective C.assemble := by
  intro z
  rcases C.covered z with ⟨v,rfl⟩ | ⟨j,x,hx,rfl⟩ | ⟨j,x,hx,rfl⟩
  · exact ⟨.inl ⟨v,()⟩,rfl⟩
  · exact ⟨.inr (.inl ⟨j,⟨x,ball_subset_closedBall hx⟩⟩),rfl⟩
  · exact ⟨.inr (.inr ⟨j,⟨x,ball_subset_closedBall hx⟩⟩),rfl⟩

variable [T2Space X]

/-- The topology on the space is precisely the topology given by gluing the cubes. -/
theorem isQuotientMap [Finite V] [Finite E] [Finite F] : IsQuotientMap C.assemble :=
  C.continuous_assemble.isClosedMap.isQuotientMap C.continuous_assemble C.surjective_assemble

private theorem closure_image {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [ProperSpace A] {f : A → X} (hc : ContinuousOn f (closedBall 0 1)) :
    closure (f '' ball 0 1) = f '' closedBall 0 1 := by
  refine le_antisymm (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed) ?_
  have hb : closure (ball (0 : A) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  rw [← hb] at hc ⊢
  exact hc.image_closure

theorem closure_edge (j : E) :
    closure (C.edge j '' ball 0 1) = C.edge j '' closedBall 0 1 :=
  closure_image (C.edge_cont j)

theorem closure_face (j : F) :
    closure (C.face j '' ball 0 1) = C.face j '' closedBall 0 1 :=
  closure_image (C.face_cont j)

theorem edge_attaches (j : E) :
    closure (C.edge j '' ball 0 1) \ (C.edge j '' ball 0 1) ⊆ range C.vertex := by
  rw [C.closure_edge j]
  rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
  rcases (mem_closedBall.mp hx).eq_or_lt with h|h
  · exact C.edge_boundary j x (mem_sphere.mpr h)
  exact (hn ⟨x,mem_ball.mpr h,rfl⟩).elim

theorem face_attaches (j : F) :
    closure (C.face j '' ball 0 1) \ (C.face j '' ball 0 1) ⊆
    range C.vertex ∪ ⋃ k, C.edge k '' ball 0 1 := by
  rw [C.closure_face j]
  rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
  rcases (mem_closedBall.mp hx).eq_or_lt with h|h
  · exact (C.face_boundary j x (mem_sphere.mpr h)).imp_right mem_iUnion.mpr
  exact (hn ⟨x,mem_ball.mpr h,rfl⟩).elim

end Cells
end Schubert.BCell
