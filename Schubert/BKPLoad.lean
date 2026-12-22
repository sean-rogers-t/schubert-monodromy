module

public import Schubert.BKPTrail

/-! # Row capacities and the first loads of an ordered list -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

def load (a : Fin s → ℕ) (r : ℕ) : ℕ :=
  ∑ i : Fin s, if i.val < r then a i else 0

/-- All but the last t strips must fill the first k−t rows. -/
def Room (x : Shape k m) (a : Fin s → ℕ) : Prop :=
  (∑ i, a i) + (∑ l, x.val l) = k*m ∧
    ∀ t : ℕ, load (fun i => m - x.val i) (k-t) ≤ load a (s-t)

end Schubert.KP
