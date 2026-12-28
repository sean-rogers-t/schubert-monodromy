module

public import ThreeGlobal.ExchangeFiniteFrames
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Charts for the diagonal degeneration

The weight of a row selection uses zero-based row indices.  Upper
echelon columns have their last nonzero entry in the chosen row.
At a nonzero parameter the graph sends Y to diag(t^j) Y, up to an
invertible change of column basis.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Diag

abbrev Mat (n k : ℕ) := Matrix (Fin n) (Fin k) ℂ

variable {n k : ℕ}

def weight (p : Fin k → Fin n) : ℕ := ∑ i, (p i).val

def minor (p : Fin k → Fin n) (X : Mat n k) : ℂ := (X.submatrix p id).det

def normAt (p : Fin k → Fin n) (X : Mat n k) : Mat n k :=
  X * (X.submatrix p id)⁻¹

def Chart (p : Fin k → Fin n) (X : Mat n k) : Prop := X.submatrix p id = 1

def Upper (p : Fin k → Fin n) (X : Mat n k) : Prop :=
  Chart p X ∧ ∀ i j, p i < j → X j i = 0

def Lower (p : Fin k → Fin n) (X : Mat n k) : Prop :=
  Chart p X ∧ ∀ i j, j < p i → X j i = 0

def scale (t : ℂ) (Y : Mat n k) : Mat n k :=
  Matrix.of fun j i => t ^ j.val * Y j i

def Graph (t : ℂ) (X Y : Mat n k) : Prop :=
  ∃ W : Mat k k, IsUnit W.det ∧ X = scale t Y * W

/-- Divided equations of the graph in a common chart. -/
def Coupled (p : Fin k → Fin n) (t : ℂ) (X Y : Mat n k) : Prop :=
  (∀ i j, p i < j → X j i = t ^ (j.val - (p i).val) * Y j i) ∧
  ∀ i j, j < p i → Y j i = t ^ ((p i).val - j.val) * X j i

end ThreePlane.Compute.LR.Diag
