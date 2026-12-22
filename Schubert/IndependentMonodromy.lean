module

public import Schubert.AnalyticInverse
public import Schubert.PairSymmetry

@[expose] public section

/-! # Actual loops and monodromy on the independent frames -/

noncomputable section
namespace Schubert.Analytic
open FrameMap Intrinsic FrameInputs

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

variable (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)


include hk hm cap total in
theorem covering : IsCoveringMap (projection ℂ α β a) :=
  cover_of_inverse hk hm cap total (inverse _ _ _)

include hk hm cap total in
theorem full (pos : ∀ i, 0 < a i) (y : Base ℂ α β a) :
    Function.Surjective ((covering hk hm cap total).monodromyPerm y) := by
  by_cases hd : 1 < Divisorial.sheetCount ℚ α β a hk
  · exact full_of_swap hk hm cap total _ (swap_of_inverse hk hm cap total pos hd
      (inverse _ _ _)) y
  have hp := (Divisorial.degree_classification ℚ hk hm pos cap total).1
  have card : Nat.card (Fiber y) = 1 :=
    (count hk hm cap total y).2.trans (by omega)
  obtain ⟨sub,_⟩ := Nat.card_eq_one_iff_unique.mp card
  have : Subsingleton ↥(projection ℂ α β a ⁻¹' {y}) := sub
  exact fun _ => ⟨1,Subsingleton.elim _ _⟩

end Schubert.Analytic
