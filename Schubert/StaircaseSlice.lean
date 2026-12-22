module

public import Schubert.StaircaseScaling

@[expose] public section

noncomputable section
namespace Schubert.Staircase

variable {k m s : ℕ}


abbrev Columns (k m s : ℕ) := Fin s → Submodule ℂ (Fin (k+m) → ℂ)

def Fits (K : Columns k m s) (X : Arr k m s) : Prop := ∀ i, X i ∈ K i

abbrev Forms (k m s : ℕ) := Fin s → ((Fin (k+m) → ℂ) →L[ℂ] ℂ)

def Normalized (K : Columns k m s) (L : Forms k m s) (X : Arr k m s) : Prop :=
  Fits K X ∧ ∀ i, L i (X i) = 1

structure Slice (K : Columns k m s) (L : Forms k m s)
    (C : Fin s → Finset (Fin (k+m))) where
  center : Arr k m s
  P : Arr k m s →L[ℂ] Arr k m s
  support : ∀ i r, center i r ≠ 0 ↔ r ∈ C i
  fixed : ∀ X : Arr k m s, (∀ i r, r ∉ C i → X i r = 0) → P X = X
  inside : ∀ X i r, r ∉ C i → P X i r = 0
  condition : ∀ X, P X = center ↔ Normalized K L X

structure Position (K : Columns k m s) (L : Forms k m s) (a : Fin s → ℕ) where
  size : ∀ i x, x ∈ K i → x ≠ 0 → k + a i ≤ (Finset.univ.filter fun r => x r ≠ 0).card
  bigger : ∀ i x, x ∈ K i → x ≠ 0 → L i x = 0 →
    k + a i + 1 ≤ (Finset.univ.filter fun r => x r ≠ 0).card
  slice : ∀ C : Fin s → Finset (Fin (k+m)), (∀ i, (C i).card = k+a i) → Slice K L C

end Schubert.Staircase
