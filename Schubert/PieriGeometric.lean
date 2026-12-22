module

public import Schubert.PieriTransport
public import Schubert.StaircaseDegree
public import Schubert.TransverseTheorem

@[expose] public section

/-! # The full Pieri count and the actual analytic action -/

noncomputable section
namespace Schubert.Pieri
open Global Divisorial Analytic

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ} {s : ℕ}
  (D : Type) [Field D] [CharZero D] (order : Fin s ≃ ι)

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)


include hm cap total in
theorem geometric_degree :
    sheetCount D α β a hk = degree (Fintype.card α) (Fintype.card β) (a ∘ order) :=
  transfer Staircase.degree_fin D order hk hm cap total

include hk hm cap total in
theorem symmetric_monodromy (pos : ∀ i, 0 < a i) :
    IsOpen {B : Space α β a | Transverse (a:=a) B} ∧
    PathConnectedSpace (Locus α β a) ∧
    ∃ cov : IsCoveringMap (project α β a),
    ∀ B : Locus α β a, Finite (Solutions (Fintype.card α) (underlying B.val)) ∧
      Nat.card (Solutions (Fintype.card α) (underlying B.val)) =
        degree (Fintype.card α) (Fintype.card β) (a ∘ order) ∧
      Function.Surjective (action cov B) := by
  obtain ⟨op,co,cov,h⟩ := transverse_theorem hk hm cap total pos
  exact ⟨op,co,cov,fun B => ⟨(h B).1,(h B).2.1.trans
    (geometric_degree ℂ order hk hm cap total),(h B).2.2.2⟩⟩

end Schubert.Pieri
