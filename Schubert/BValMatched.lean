module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

/-! # Geometric interface for two hemispheres of the base -/

noncomputable section
namespace Schubert.BVal

open Set Metric

/-- The lower sides parametrize one common equator, including regular
infinity at both endpoints. The three other sides of each square
collapse to that same regular point. -/
structure Hemispheres {X : Type*} (D : Set X) (T : Finset ℝ)
    (F : Bool → ℝ × ℝ → X) : Prop where
  inside : ∀ t ∈ T, t ∈ Ioo (-1) 1
  size : T.card = D.ncard
  seam : ∀ t ∈ Icc (-1) 1, F true (t,-1) = F false (t,-1)
  bad : ∀ t ∈ Icc (-1) 1, F true (t,-1) ∈ D ↔ t ∈ T
  collapse : ∀ (b : Bool) (x : ℝ × ℝ), x ∈ closedBall 0 1 →
    x.1 = -1 ∨ x.1 = 1 ∨ x.2 = 1 → F b x = F true (-1,-1)
  same : ∀ (b b' : Bool) (x y : ℝ × ℝ), x ∈ closedBall 0 1 → y ∈ closedBall 0 1 →
    F b x = F b' y →
    (b = b' ∧ x = y) ∨ (x = y ∧ x.2 = -1) ∨
      ((x.1 = -1 ∨ x.1 = 1 ∨ x.2 = 1) ∧ (y.1 = -1 ∨ y.1 = 1 ∨ y.2 = 1))
  cover : ∀ z, ∃ b x, x ∈ closedBall 0 1 ∧ F b x = z

end Schubert.BVal

