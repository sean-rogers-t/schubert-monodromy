module

public import Schubert.PenMain

@[expose] public section

/-! # Auxiliary transverse cuts of the pencil curve -/

noncomputable section
namespace Schubert.BCut
open PenFlag Intrinsic Module
open scoped Classical

variable {α β ι κ : Type} [Fintype α] [Fintype β] {a : ι → ℕ} {i : ι}

/-- Relax just the chosen condition by one. A zero part is retained. -/
def reduced (a : ι → ℕ) (i j : ι) := if j = i then a j - 1 else a j

/-- The stationary planes and the upper bound in the moving position. -/
def W (P : Flag ℂ α β a i) (j : ι) : Submodule ℂ (Ambient ℂ α β) :=
  if e : j = i then P.hi else P.fixed ⟨j,e⟩

def add (b : ι → ℕ) (j : Option ι) := j.elim 1 b

def insert (U : ι → Submodule ℂ (Ambient ℂ α β))
    (T : Submodule ℂ (Ambient ℂ α β)) (j : Option ι) := j.elim T U

def raiseAt (b : ι → ℕ) (j l : ι) := if l = j then b l + 1 else b l

/-- Intrinsic transversality and the exact finite number of actual solution planes. -/
structure Counted [Fintype κ] (c : κ → ℕ) (U : κ → Submodule ℂ (Ambient ℂ α β)) : Prop where
  dim : ∀ j, finrank ℂ (U j) = 1 + (Fintype.card β - c j)
  finite : Finite (Solutions (Fintype.card α) U)
  count : Nat.card (Solutions (Fintype.card α) U) =
    Presentation.number (Fintype.card α) (Fintype.card β) c
  lines : ∀ H : Solutions (Fintype.card α) U, ∀ j, finrank ℂ (H.val ⊓ U j : Submodule ℂ _) = 1
  regular : ∀ H : Solutions (Fintype.card α) U, Regular H.val U

/-- Auxiliary planes exist on one common open in the original flag space. -/
structure Cuts [Fintype ι] (P : Flag ℂ α β a i) : Prop where
  plucker : ∃ T, Counted (add (reduced a i)) (insert (W P) T)
  hyper : ∀ j, reduced a i j < Fintype.card β →
    ∃ T, T ≤ W P j ∧ Counted (raiseAt (reduced a i) j) (Function.update (W P) j T)
  lines : ∀ H : Solutions (Fintype.card α) (W P), ∀ j,
    finrank ℂ (H.val ⊓ W P j : Submodule ℂ _) = 1
  avoids : ∀ H : Solutions (Fintype.card α) (W P), H.val ⊓ P.lo = ⊥

end Schubert.BCut
