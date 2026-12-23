module

public import ThreeBridge.Action
public import ThreeFlags.Extension

/-!
# The action at the generic point of the full flag chart

The strict lower coordinates alone need to lie in the base field. In particular
the independent upper coordinates used to study tangents on a divisor play no
role in the generic Galois action.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open MvPolynomial Equiv

variable {K F E ι : Type*} [Field K] [Field F] [Field E] [Algebra F E] {n k : ℕ}

theorem fixedEntries_cell (F : Type*) [Field F] [Algebra F E]
    {y : ι × Fin n × Fin n → E}
    (hy : ∀ t : ↥(strictIndices ι n), y t.val ∈ Set.range (algebraMap F E)) :
    FixedEntries F (cellFrame y) := by
  apply fixedEntries_of_range
  intro i j r
  rw [cellFrame, basisOfColumns_coe, lower]
  split
  next h => exact hy ⟨(i, j, r), h⟩
  split
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

/-- The array for the unitriangular representative over an extension field. -/
def cellOver (E : Type*) [Field E] [Algebra F E] (x : ↥(strictIndices ι n) → F) :
    ι × Fin n × Fin n → E :=
  fun t => if h : t.2.1 < t.2.2 then algebraMap F E (x ⟨t, h⟩) else 0

theorem cellOver_strict (E : Type*) [Field E] [Algebra F E]
    (x : ↥(strictIndices ι n) → F) (t : ↥(strictIndices ι n)) :
    cellOver E x t.val = algebraMap F E (x t) := dite_eq_left t.property

theorem fixedEntries_cellOver (E : Type*) [Field E] [Algebra F E]
    (x : ↥(strictIndices ι n) → F) : FixedEntries F (cellFrame (cellOver E x)) :=
  fixedEntries_cell F (fun t => ⟨x t, (cellOver_strict E x t).symm⟩)

/-- The function field of the product of flag cells. -/
abbrev CellField (K ι : Type*) [Field K] (n : ℕ) :=
  FractionRing (MvPolynomial ↥(strictIndices ι n) K)

def cellVariables (K ι : Type*) [Field K] (n : ℕ) :
    ↥(strictIndices ι n) → CellField K ι n :=
  fun t => algebraMap (MvPolynomial ↥(strictIndices ι n) K) _ (X t)

theorem cellVariables_independent (K ι : Type*) [Field K] (n : ℕ) :
    AlgebraicIndependent K (cellVariables K ι n) := by
  let R := MvPolynomial ↥(strictIndices ι n) K
  let f := IsScalarTower.toAlgHom K R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  exact (algebraicIndependent_X _ K).map (f := f) hf.injOn

/-- A concrete geometric generic full flag tuple. -/
def geometricCell (K ι : Type*) [Field K] (n : ℕ) :
    ι → Frame (AlgebraicClosure (CellField K ι n)) (Fin n) :=
  cellFrame (cellOver (AlgebraicClosure (CellField K ι n)) (cellVariables K ι n))

theorem fixedEntries_geometricCell (K ι : Type*) [Field K] (n : ℕ) :
    FixedEntries (CellField K ι n) (geometricCell K ι n) :=
  fixedEntries_cellOver _ (cellVariables K ι n)

/-- No field or generic tuple is left to choose in this action. -/
def geometricAction (K : Type*) [Field K] (n m : ℕ) (a : ι → Fin k → ℕ) :
    let F := CellField K ι n
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Perm ↥(solutions (geometricCell K ι n) a m) :=
  solutionAction a m (fixedEntries_geometricCell K ι n)

end ThreePlane.Frame

