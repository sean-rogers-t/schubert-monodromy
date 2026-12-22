module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

/-! # Two-dimensional cellular data on an actual space

Edges and faces use the real interval and the square, both centered at zero
with radius one. The product norm is the maximum norm. Each characteristic
map is defined everywhere for convenience. Only its restriction to the
closed cube matters. The boundary may identify many points.
-/

noncomputable section
namespace Schubert.BCell
open Metric Set Topology

structure Cells (X V E F : Type) [TopologicalSpace X] where
  vertex : V → X
  edge : E → ℝ → X
  face : F → ℝ × ℝ → X
  vertex_inj : Function.Injective vertex
  edge_cont : ∀ j, ContinuousOn (edge j) (closedBall 0 1)
  face_cont : ∀ j, ContinuousOn (face j) (closedBall 0 1)
  edge_emb : ∀ j, IsEmbedding ((ball 0 1).domRestrict (edge j))
  face_emb : ∀ j, IsEmbedding ((ball 0 1).domRestrict (face j))
  edge_inj : ∀ j k, ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1, edge j x = edge k y → j = k ∧ x = y
  face_inj : ∀ j k, ∀ x ∈ ball 0 1, ∀ y ∈ ball 0 1, face j x = face k y → j = k ∧ x = y
  edge_ne_vertex : ∀ j, ∀ x ∈ ball 0 1, ∀ v, edge j x ≠ vertex v
  face_ne_vertex : ∀ j, ∀ x ∈ ball 0 1, ∀ v, face j x ≠ vertex v
  face_ne_edge : ∀ j, ∀ x ∈ ball 0 1, ∀ k, ∀ y ∈ ball 0 1, face j x ≠ edge k y
  edge_boundary : ∀ j, ∀ x ∈ sphere 0 1, edge j x ∈ range vertex
  face_boundary : ∀ j, ∀ x ∈ sphere 0 1, face j x ∈ range vertex ∨
    ∃ k, face j x ∈ edge k '' ball 0 1
  covered : ∀ z, z ∈ range vertex ∨ (∃ j, z ∈ edge j '' ball 0 1) ∨
    ∃ j, z ∈ face j '' ball 0 1

namespace Cells
variable {X Y V E F : Type} [TopologicalSpace X] [TopologicalSpace Y]

def map (C : Cells X V E F) (e : X ≃ₜ Y) : Cells Y V E F where
  vertex := e ∘ C.vertex
  edge j := e ∘ C.edge j
  face j := e ∘ C.face j
  vertex_inj := e.injective.comp C.vertex_inj
  edge_cont j := e.continuous.comp_continuousOn (C.edge_cont j)
  face_cont j := e.continuous.comp_continuousOn (C.face_cont j)
  edge_emb j := e.isEmbedding.comp (C.edge_emb j)
  face_emb j := e.isEmbedding.comp (C.face_emb j)
  edge_inj j k x hx y hy h := C.edge_inj j k x hx y hy (e.injective h)
  face_inj j k x hx y hy h := C.face_inj j k x hx y hy (e.injective h)
  edge_ne_vertex j x hx v h := C.edge_ne_vertex j x hx v (e.injective h)
  face_ne_vertex j x hx v h := C.face_ne_vertex j x hx v (e.injective h)
  face_ne_edge j x hx k y hy h := C.face_ne_edge j x hx k y hy (e.injective h)
  edge_boundary j x hx := by
    obtain ⟨v,hv⟩ := C.edge_boundary j x hx
    exact ⟨v,congrArg e hv⟩
  face_boundary j x hx := by
    rcases C.face_boundary j x hx with ⟨v,hv⟩ | ⟨k,y,hy,h⟩
    · exact .inl ⟨v,congrArg e hv⟩
    · exact .inr ⟨k,y,hy,congrArg e h⟩
  covered z := by
    obtain ⟨x,rfl⟩ := e.surjective z
    rcases C.covered x with ⟨v,rfl⟩ | ⟨j,y,h,rfl⟩ | ⟨j,y,h,rfl⟩
    · exact .inl ⟨v,rfl⟩
    · exact .inr (.inl ⟨j,y,h,rfl⟩)
    · exact .inr (.inr ⟨j,y,h,rfl⟩)

end Cells
end Schubert.BCell
