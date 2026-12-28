module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! A rank-two quotient chart for the two-row Schubert problem. -/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart

open Module

abbrev U := Fin 2 → ℂ
abbrev V (n : ℕ) := Fin n → ℂ
abbrev Mat (n : ℕ) := Fin n → U
abbrev Index {ι : Type} (q : ℕ) (d : ι → ℕ) := Fin q ⊕ (Σ i, Fin (d i + 1))
abbrev Data {ι : Type} (n q : ℕ) (d : ι → ℕ) := Index q d → V n
abbrev Point (n : ℕ) (ι : Type) := Mat n × (ι → U)
abbrev Anchor (n : ℕ) (ι : Type) := (Fin 2 → Fin n) × (ι → Fin 2)
abbrev Target {ι : Type} (q : ℕ) (d : ι → ℕ) :=
  (Fin 2 → U) × (ι → ℂ) × (Fin q → U) × ((i : ι) → Fin (d i + 1) → ℂ)

variable {n q : ℕ} {ι : Type} {d : ι → ℕ}

def det (x y : U) : ℂ := x 0 * y 1 - x 1 * y 0

def col (M : Mat n) (x : V n) : U := fun i => ∑ j, M j i * x j

def pin (i : Fin 2) : U := Pi.single i 1

def Free (x : Data n q d) : Prop :=
  AlgebraicIndependent ℚ (fun p : Index q d × Fin n => x p.1 p.2)

def Square [Fintype ι] (n q : ℕ) (d : ι → ℕ) : Prop :=
  2 * n = 4 + 2 * q + ∑ i, d i

def Normal (p : Anchor n ι) (u : Point n ι) : Prop :=
  (∀ i, u.1 (p.1 i) = pin i) ∧ ∀ i, u.2 i (p.2 i) = 1

def Solved (x : Data n q d) (u : Point n ι) : Prop :=
  (∀ j, col u.1 (x (.inl j)) = 0) ∧
  ∀ i j, det (u.2 i) (col u.1 (x (.inr ⟨i,j⟩))) = 0

def Velocity (p : Anchor n ι) (x : Data n q d) (u v : Point n ι) : Target q d :=
  (fun i => v.1 (p.1 i), fun i => v.2 i (p.2 i), fun j => col v.1 (x (.inl j)),
    fun i j => det (v.2 i) (col u.1 (x (.inr ⟨i,j⟩))) +
      det (u.2 i) (col v.1 (x (.inr ⟨i,j⟩))))

def Rigid (p : Anchor n ι) (x : Data n q d) (u : Point n ι) : Prop :=
  ∀ v, Velocity p x u v = 0 → v = 0

def Planes (x : Data n q d) : Set (Submodule ℂ (V n)) :=
  {H | finrank ℂ H + 2 = n ∧ (∀ j, x (.inl j) ∈ H) ∧
    ∀ i, ∃ L : Submodule ℂ (V n), H ≤ L ∧ L ≠ ⊤ ∧ ∀ j, x (.inr ⟨i,j⟩) ∈ L}

end ThreePlane.Compute.LR.Chart
