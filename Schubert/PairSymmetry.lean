module

public import Schubert.PairLoops
public import Schubert.SheetsSymmetric

@[expose] public section

/-!
# Full topological monodromy from one swap on independent frames

The required swap may occur over any independent input. Double
transitivity and the finiteness of the solution set give full symmetry
there. Path transfer gives the conclusion at every independent input.
-/

noncomputable section
namespace Schubert.Analytic
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem full_of_swap (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (cov : IsCoveringMap (projection ℂ α β a))
    (swap : ∃ b : Base ℂ α β a, ∃ γ : FundamentalGroup _ b, (cov.monodromyPerm b γ).IsSwap)
    (y : Base ℂ α β a) : Function.Surjective (cov.monodromyPerm y) := by
  obtain ⟨b,γ,P,Q,h,eq⟩ := swap
  obtain ⟨p⟩ := (base_connected α β a).joined b y
  have fin := Elimination.finite_framed hk hm cap total b.val
    (Elimination.principal_independent b.property)
  have : Finite (projection ℂ α β a ⁻¹' {b}) :=
    Finite.of_injective (fiberEquiv b) (fiberEquiv b).injective
  refine full_along_path cov p (Sheets.full_of_transposition (cov.monodromyPerm b)
    (double_transitive hk hm cap total cov b) γ P Q h ?_ ?_ ?_)
  · rw [eq,Equiv.swap_apply_left]
  · rw [eq,Equiv.swap_apply_right]
  intro z hz hz'
  rw [eq,Equiv.swap_apply_of_ne_of_ne hz hz']

end Schubert.Analytic
