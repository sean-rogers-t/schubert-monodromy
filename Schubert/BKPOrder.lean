module

public import Schubert.BKPChoice

/-! # An adjacent degree test for whether two pencils tie -/

@[expose] public section

noncomputable section
namespace Schubert.KP
open Presentation
open scoped Classical

variable {k m s : ℕ}

def Criterion (k m x y : ℕ) (c : Fin s → ℕ) : Prop :=
  BGen.g k m (two x (y-1) c) < BGen.g k m (two (x-1) y c) ↔
    number k m (two (x+1) (y-1) c) + 1 < number k m (two x y c)

end Schubert.KP
