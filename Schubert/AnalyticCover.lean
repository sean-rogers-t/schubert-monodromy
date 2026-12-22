module

public import Schubert.AnalyticSections
public import Mathlib.Topology.Covering.Basic

@[expose] public section

/-! # Finite local homeomorphisms of constant degree are coverings -/

namespace Schubert.Analytic
open Set Topology

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- A finite local homeomorphism of constant cardinality is a covering.
Only the source needs to be Hausdorff. -/
theorem cover_of_constant [T2Space E] (f : E → B) (h : IsLocalHomeomorph f) (d : ℕ)
    (count : ∀ b : B, Finite {x // f x = b} ∧ Nat.card {x // f x = b} = d) :
    IsCoveringMap f := by
  have closed := closed_of_constant f h.isOpenMap d count
  intro b
  apply closed.isEvenlyCovered_of_openPartialHomeomorph (count b).1
  intro x _
  obtain ⟨e,hx,eq⟩ := h x
  exact ⟨e,hx,eq.symm⟩

end Schubert.Analytic
