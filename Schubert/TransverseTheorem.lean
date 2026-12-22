module

public import Schubert.TopologicalMonodromy
public import Schubert.AnalyticComparison
public import Schubert.IntersectionDegree

@[expose] public section

/-!
# Topological monodromy and the determinantal intersection cycle

The integer is computed with local lengths. The Chow ring comparison
with the class product is separate from this scheme statement.
-/

noncomputable section
namespace Schubert.Analytic
open FrameMap Intrinsic FrameInputs

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}


open Global Divisorial AlgebraicGeometry Intersection

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)


include hk cap total in
theorem locus_open :
    IsOpen {B : Space α β a | Transverse (a:=a) B} := by
  have op := (unbranched ℂ α β a).isOpen.preimage
    (continuous_input (α:=α) (β:=β) (a:=a))
  convert op using 1
  ext B
  exact transverse_iff ℂ hk cap total B

include hk hm cap total in
/-- The covering, action, and degree of the actual transverse intersection. -/
theorem transverse_theorem (pos : ∀ i, 0 < a i) :
    IsOpen {B : Space α β a | Transverse (a:=a) B} ∧
    PathConnectedSpace (Locus α β a) ∧
    ∃ cov : IsCoveringMap (project α β a),
    ∀ B : Locus α β a,
      letI := (Intersection.etale B.val hk cap total B.property).1
      letI := Cycles.finite_source (toField B.val)
      Finite (Solutions (Fintype.card α) (underlying B.val)) ∧
      Nat.card (Solutions (Fintype.card α) (underlying B.val)) = sheetCount ℂ α β a hk ∧
      AlgebraicCycle.degree (toField B.val) (Cycles.fundamental (toField B.val)) =
        sheetCount ℂ α β a hk ∧
      Function.Surjective (action cov B) := by
  obtain ⟨conn,cov,h⟩ := topological_theorem hk hm cap total pos
  exact ⟨locus_open hk cap total,conn,cov,fun B =>
    ⟨(h B).1,(h B).2.1,Intersection.degree B.val hk hm cap total B.property,(h B).2.2⟩⟩


end Schubert.Analytic
