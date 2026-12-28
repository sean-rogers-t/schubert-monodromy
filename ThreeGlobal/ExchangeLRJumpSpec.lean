module

public import ThreeGlobal.DualFiber
public import Mathlib.Data.Fin.VecNotation

/-!
# The elementary two-row degree identity

Two independent flat conditions have positive weights `a+1` and `b+1`.
Both alternatives retain the original ambient space and rectangle.
The second alternative has one height-two column at the first label.
-/

@[expose] public section
namespace ThreePlane.Compute.LR

open ThreePlane.Frame ThreePlane.Duality

variable {ι : Type}

def start (a b : ℕ) (d : ι → ℕ) : Option (Option ι) → Fin 2 → ℕ
  | none => ![a + 1, 0]
  | some none => ![b + 1, 0]
  | some (some i) => ![d i, 0]

def fused (a b : ℕ) (d : ι → ℕ) : Option ι → Fin 2 → ℕ
  | none => ![a + b + 2, 0]
  | some i => ![d i, 0]

def short (a b : ℕ) (d : ι → ℕ) : Option (Option ι) → Fin 2 → ℕ
  | none => ![a + 1, 1]
  | some none => ![b, 0]
  | some (some i) => ![d i, 0]

/-- The geometric step needed for the induction. -/
def Jump : Prop :=
  ∀ {ι : Type} [Fintype ι] (m a b : ℕ) (d : ι → ℕ),
    Shape (start a b d) (2+m) m →
    Shape (fused a b d) (2+m) m →
    Shape (short a b d) (2+m) m →
    genericDegree ℚ (2+m) m (start a b d) =
      genericDegree ℚ (2+m) m (fused a b d) + genericDegree ℚ (2+m) m (short a b d)

end ThreePlane.Compute.LR
