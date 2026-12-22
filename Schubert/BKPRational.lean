module

public import Schubert.BKPTheorem

/-! # Predicting positive genus using only the relaxed parts -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

/-- Discard zero parts and cancel each full row against one unit of rank.
In rank two the presence of a strip one short of the width also matters. -/
def highGenus (k m : ℕ) (b : Fin s → ℕ) : Prop :=
  let r := k - (Finset.univ.filter fun i => b i = m).card
  let n := (Finset.univ.filter fun i => 0 < b i ∧ b i < m).card
  (3 ≤ r ∧ r+2 ≤ n) ∨ (r = 2 ∧ 5 ≤ n ∧ ∀ i, 0 < b i → b i ≠ m-1)

def positiveTest (k m : ℕ) (b : Fin s → ℕ) : Prop :=
  0 < BGen.g k m b ↔ highGenus k m b

end Schubert.KP
