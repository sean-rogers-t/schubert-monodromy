module

public import Schubert.PresentationPieri

@[expose] public section

/-! # Schur classes indexed by the partitions in the rectangle -/

noncomputable section
namespace Schubert.Presentation
open Alternant

/-- Partitions contained in a rectangle of height k and width m. -/
abbrev Shape (k m : ℕ) := {x : Fin k → ℕ // Antitone x ∧ ∀ i, x i ≤ m}

instance shapeFinite (k m : ℕ) : Finite (Shape k m) :=
  Finite.of_injective
    (fun x : Shape k m => fun i => (⟨x.val i, Nat.lt_succ_of_le (x.property.2 i)⟩ : Fin (m+1)))
    (fun _ _ e => Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i)))

/-- The Jacobi–Trudi determinant for a partition in the rectangle. -/
def basisClass (k m : ℕ) (x : Shape k m) := mk k m (schur (weight x.val))

end Schubert.Presentation
