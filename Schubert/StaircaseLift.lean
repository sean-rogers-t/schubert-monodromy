module

public import Schubert.StaircaseSlice

@[expose] public section

noncomputable section
namespace Schubert.Staircase

variable {k m s : ℕ}

open Filter Topology

def mask (C : Fin s → Finset (Fin (k+m))) (X : Arr k m s) : Arr k m s :=
  fun i r => if r ∈ C i then X i r else 0

structure Lift (C : Fin s → Finset (Fin (k+m))) (X : Arr k m s) where
  M : ℂ × Arr k m s → Arr k m s
  smooth : ContDiffAt ℂ 1 M (0,X)
  start : ∀ᶠ Y in 𝓝 X, M (0,Y) = mask C Y
  low : ∀ (t : ℂ), t ≠ 0 → ∀ Y, Low t (M (t,Y))

end Schubert.Staircase
