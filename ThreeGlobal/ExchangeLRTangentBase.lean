module

public import ThreeGlobal.ExchangeLRDiag
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Free entries of Grassmannian charts

Row and column indices start at zero. The same pivot rows give three
charts, depending on the permitted nonpivot entries of each column.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Tangent

open Diag

inductive Mode
  | big | upper | lower
  deriving DecidableEq

variable {ι : Type} {n k : ℕ}

def Free (F : ι → Mat n n) : Prop :=
  AlgebraicIndependent ℚ (fun t : ι × Fin n × Fin n => F t.1 t.2.2 t.2.1)

def Normal (b : Mode) (P : Fin k → Fin n) (X : Mat n k) : Prop :=
  match b with
  | .big => Diag.Chart P X
  | .upper => Upper P X
  | .lower => Lower P X

def codim (P : Fin k → Fin n) : ℕ := ∑ j, (n-k+j.val - (P j).val)

def dim (b : Mode) (P : Fin k → Fin n) : ℕ :=
  match b with
  | .big => k * (n-k)
  | .upper => ∑ j, ((P j).val - j.val)
  | .lower => codim P

def candidates (b : Mode) (P : Fin k → Fin n) (j : Fin k) : Finset (Fin n) :=
  match b with
  | .big => Finset.univ
  | .upper => Finset.Iio (P j)
  | .lower => Finset.Ioi (P j)

def rows (b : Mode) (P : Fin k → Fin n) (j : Fin k) : Finset (Fin n) :=
  candidates b P j \ Finset.univ.image P

abbrev Slot (b : Mode) (P : Fin k → Fin n) := Σ j, ↥(rows b P j)

def Moves (b : Mode) (P : Fin k → Fin n) (X : Mat n k) : Prop :=
  ∀ i j, i ∉ rows b P j → X i j = 0

def Solved (F : ι → Mat n n) (X : Mat n k) (W : ι → Mat k k) (Z : ι → Mat n k) : Prop :=
  ∀ i, X * W i = F i * Z i

def Rigid (b : Mode) (P : Fin k → Fin n) (R : ι → Fin k → Fin n)
    (F : ι → Mat n n) (X : Mat n k) (W : ι → Mat k k) : Prop :=
  ∀ (U : Mat n k) (A : ι → Mat k k) (B : ι → Mat n k),
    Moves b P U → (∀ i, Moves .upper (R i) (B i)) →
    (∀ i, U * W i + X * A i = F i * B i) → U = 0 ∧ A = 0 ∧ B = 0

variable {b : Mode} {P : Fin k → Fin n} {X : Mat n k}

theorem Normal.chart (h : Normal b P X) : Diag.Chart P X := by
  cases b
  · exact h
  · exact h.1
  · exact h.1

theorem Normal.pivot (h : Normal b P X) (i j : Fin k) :
    X (P i) j = if i = j then 1 else 0 := by
  have e := congrArg (fun A : Mat k k => A i j) h.chart
  exact e.trans (Matrix.one_apply ..)

theorem mem_rows (b : Mode) (P : Fin k → Fin n) (i : Fin n) (j : Fin k) :
    i ∈ rows b P j ↔ i ∈ candidates b P j ∧ ∀ l, P l ≠ i := by
  simp [rows]

theorem Normal.fixed (h : Normal b P X) (i : Fin n) (j : Fin k) (hi : i ∉ rows b P j) :
    X i j = if P j = i then 1 else 0 := by
  have hp : Function.Injective P := by
    intro r t e
    by_contra ne
    have d := h.pivot r t
    rw [e, h.pivot, ite_eq_left rfl, ite_eq_right ne] at d
    exact one_ne_zero d
  by_cases e : ∃ r, P r = i
  · obtain ⟨r,rfl⟩ := e
    simp only [h.pivot, hp.eq_iff, eq_comm]
  have f : ∀ r, P r ≠ i := not_exists.mp e
  have g : i ∉ candidates b P j := fun t => hi ((mem_rows ..).mpr ⟨t,f⟩)
  rw [ite_eq_right (f j)]
  cases b
  · exact (g (Finset.mem_univ _)).elim
  · exact h.2 _ _ (lt_of_le_of_ne (not_lt.mp fun t => g (Finset.mem_Iio.mpr t)) (f j))
  exact h.2 _ _ (lt_of_le_of_ne (not_lt.mp fun t => g (Finset.mem_Ioi.mpr t)) (f j).symm)

end ThreePlane.Compute.LR.Tangent
