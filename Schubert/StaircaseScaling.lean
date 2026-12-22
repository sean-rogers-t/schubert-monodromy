module

public import Schubert.AnalyticPolynomial

@[expose] public section

noncomputable section
namespace Schubert.Staircase

variable {k m s : ℕ}


abbrev Arr (k m s : ℕ) := Fin s → Fin (k+m) → ℂ

def sX (t : ℂ) (X : Arr k m s) : Arr k m s :=
  fun i r => t ^ (i.val * r.val) * X i r

def Low (t : ℂ) (X : Arr k m s) : Prop :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range (sX t X))) ≤ k

def ColumnEq (X Y : Arr k m s) : Prop :=
  ∀ i, ∃ c : ℂ, c ≠ 0 ∧ X i = c • Y i

/-- Nonzero columns in the given inputs whose rescaled matrix has rank ≤ k. -/
abbrev Admissible (K : Fin s → Submodule ℂ (Fin (k+m) → ℂ)) (t : ℂ) :=
  {X : Arr k m s // (∀ i, X i ≠ 0) ∧ (∀ i, X i ∈ K i) ∧ Low (k:=k) (m:=m) t X}

end Schubert.Staircase
