module

public import Schubert.MatrixModel

@[expose] public section

/-! # Fold witnesses at the zero graph -/

namespace Schubert.Fold
open Augmented Matrix

variable {K α β ι : Type*} [Field K] [Fintype α] [Fintype β] {a : ι → ℕ}

def Witness (a : ι → ℕ) (v : ι → α → K)
    (B : ∀ i, Matrix β (Fin (Fintype.card β - a i)) K)
    (C : ∀ i, Matrix α (Fin (Fintype.card β - a i)) K) : Prop :=
  (∀ i, v i ≠ 0) ∧ (∀ i, Function.Injective (B i).mulVec) ∧
  ∃ x : Block K α β a, x ≠ 0 ∧
    (∀ i, x.1 *ᵥ v i + B i *ᵥ x.2 i = 0) ∧
    (∀ y : Block K α β a, (∀ i, y.1 *ᵥ v i + B i *ᵥ y.2 i = 0) →
      ∃ c : K, y = c • x) ∧
    ¬ ∃ y : Block K α β a, ∀ i, y.1 *ᵥ v i + B i *ᵥ y.2 i =
      x.1 *ᵥ (C i *ᵥ x.2 i)

end Schubert.Fold
