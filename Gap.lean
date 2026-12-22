module

public import Schubert
public import Gap.Apply
public import Gap.Bound

/-! # Quantitative comparison of one-input pencils -/

@[expose] public section
noncomputable section
namespace Schubert.Special
open Presentation KP BGen

/-- All moving slots retain the generality of the one-input theorem.
For unequal sizes, the loss of ordinary degree bounds the genus gain
and half of the branch count gain, up to an additive one. -/
theorem one_input_gap (k m s : ℕ) (a : Fin s → ℕ)
    (hk : 0 < k) (hm : 0 < m)
    (pos : ∀ i, 0 < a i) (cap : ∀ i, a i ≤ m) (total : ∑ i, a i = k*m) :
    let d := number k m a
    ∃ γ B : Fin s → ℕ,
      (∀ i, (γ i : ℤ) = g k m (BCut.reduced a i) ∧ (B i : ℤ) = 2 * half k m a i ∧
        BGen.InOrder (α:=Fin k) (β:=Fin m) (a:=a) i d (γ i) (B i)) ∧
      ∀ i j, a j < a i →
        let δ := (d : ℤ) - number k m (shifted a i j)
        γ j ≤ γ i ∧ B j ≤ B i ∧
        (B i : ℤ) - B j = 2 * ((γ i : ℤ) - γ j) ∧
        δ ≤ 1 + (γ i : ℤ) - γ j ∧
        2 * (δ - 1) ≤ (B i : ℤ) - B j ∧
        (B j < B i ↔ 2 ≤ δ) :=
  one_input_gap_of_bound (@KP.Gap.bound) k m s a hk hm pos cap total

end Schubert.Special
