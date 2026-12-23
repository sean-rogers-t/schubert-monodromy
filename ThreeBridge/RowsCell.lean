module

public import ThreeBridge.RowsAmbient
public import ThreeFlags.Cell
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinantal rows over the full flag cell

The adjugate of each lower unitriangular matrix is its inverse over every
commutative ring. The suffix rows form the annihilator of the initial
columns. This gives one polynomial family of rows that commutes with all
specializations of the coefficient ring.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

variable {L A B ι : Type*} [Field L] [CommRing A] [CommRing B] {n k m : ℕ}


/-- Row first in the matrix, column first in the input parameters. -/
def cellMatrix (y : ι × Fin n × Fin n → A) (i : ι) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun r j => if j < r then y (i,j,r) else if j = r then 1 else 0

theorem cellMatrix_det (y : ι × Fin n × Fin n → A) (i : ι) :
    (cellMatrix y i).det = 1 := by
  have ht : (cellMatrix y i).IsLowerTriangular := by
    intro r j hj
    have h : r < j := hj
    simp [cellMatrix, not_lt.mpr h.le, h.ne']
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [cellMatrix]

theorem cellMatrix_map (f : A →+* B) (y : ι × Fin n × Fin n → A) (i : ι) :
    f.mapMatrix (cellMatrix y i) = cellMatrix (f ∘ y) i := by
  ext r j
  simp [cellMatrix, apply_ite f]

/-- Pad the family of suffix rows with zeros up to the ambient dimension. -/
def suffixRows (G : Matrix (Fin n) (Fin n) A) (t : ℕ) (i : Fin n) :
    Fin n → A := if i.val < t then 0 else G.adjugate.row i

theorem suffixRows_map (f : A →+* B) (G : Matrix (Fin n) (Fin n) A)
    (t : ℕ) (i j : Fin n) :
    f (suffixRows G t i j) = suffixRows (f.mapMatrix G) t i j := by
  unfold suffixRows
  split
  · exact map_zero f
  · rw [← f.map_adjugate]
    rfl

def cellRows (y : ι × Fin n × Fin n → A) (a : ι → Fin k → ℕ) (m : ℕ)
    (z : ι × Fin k) : Fin n → Fin n → A :=
  suffixRows (cellMatrix y z.1) (prescribedPivots m (a z.1) z.2)

theorem cellRows_map (f : A →+* B) (y : ι × Fin n × Fin n → A)
    (a : ι → Fin k → ℕ) (m : ℕ) :
    (fun z i j => f (cellRows y a m z i j)) = cellRows (f ∘ y) a m := by
  funext z i j
  rw [cellRows, suffixRows_map, cellMatrix_map]
  rfl

variable {G : Matrix (Fin n) (Fin n) A}

theorem rowRead_suffixRows (hG : G.det = 1) (t : ℕ) (i j : Fin n) :
    rowRead (suffixRows G t i) (G.col j) =
      if i.val < t then 0 else if i = j then 1 else 0 := by
  unfold suffixRows
  split
  · simp [rowRead_apply]
  rw [rowRead_apply]
  change (G.adjugate * G) i j = _
  rw [Matrix.adjugate_mul, hG, one_smul, Matrix.one_apply]

theorem span_columns_of_det_one (hG : G.det = 1) :
    Submodule.span A (Set.range G.col) = ⊤ := by
  rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
  intro x
  exact ⟨G.adjugate.mulVec x, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      hG, one_smul, Matrix.one_mulVec]⟩

/-- The dual annihilator is generated over A itself, even if A has nilpotents. -/
theorem span_suffixRows (hG : G.det = 1) (t : ℕ) :
    Submodule.span A (Set.range fun i => rowRead (suffixRows G t i)) =
      (Submodule.span A (G.col '' {j | j.val < t})).dualAnnihilator := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change rowRead (suffixRows G t i) ∈
      (Submodule.span A (G.col '' {j | j.val < t})).dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    have hker : Submodule.span A (G.col '' {j | j.val < t}) ≤
        (rowRead (suffixRows G t i)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, rowRead_suffixRows hG]
      by_cases h : i = j
      · subst i
        exact ite_eq_left hj
      · simp [h]
    exact fun _ hx => LinearMap.mem_ker.mp (hker hx)
  · intro φ hφ
    have he : φ = ∑ i, φ (G.col i) • rowRead (suffixRows G t i) := by
      apply LinearMap.ext_on_range (span_columns_of_det_one hG)
      intro j
      rw [LinearMap.sum_apply, Finset.sum_eq_single j]
      · rw [LinearMap.smul_apply, rowRead_suffixRows hG, ite_eq_left rfl]
        split
        next hj =>
          have hz := (Submodule.mem_dualAnnihilator _).mp hφ (G.col j)
            (Submodule.subset_span ⟨j, hj, rfl⟩)
          rw [hz, zero_smul]
        next => rw [smul_eq_mul, mul_one]
      · intro i _ hij
        simp [rowRead_suffixRows hG, hij]
      · simp
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem cellMatrix_columns (y : ι × Fin n × Fin n → L) (i : ι) :
    (cellMatrix y i).col = cellFrame y i := by
  rw [cellFrame, basisOfColumns_coe]
  rfl

theorem rowSpans_cellRows (y : ι × Fin n × Fin n → L) (a : ι → Fin k → ℕ) (m : ℕ) :
    RowSpans (cellFrame y) a m (cellRows y a m) := by
  intro z
  unfold cellRows
  rw [span_suffixRows (cellMatrix_det y z.1), cellMatrix_columns]
  rfl

theorem cellRows_solution (y : ι × Fin n × Fin n → L) (a : ι → Fin k → ℕ) (m : ℕ)
    {W : Submodule L (Fin n → L)} (hd : finrank L W = k) :
    RowCuts (cellRows y a m) W ↔ Solution (cellFrame y) a m W :=
  rowCuts_field_iff (rowSpans_cellRows y a m) hd

theorem cellRows_ambientCuts [Algebra L A] (y : ι × Fin n × Fin n → L)
    (a : ι → Fin k → ℕ) (m : ℕ) (W : Submodule A (Fin n → A)) :
    RowCuts (cellRows (algebraMap L A ∘ y) a m) W ↔
      AmbientCuts (Solution.subspaces (cellFrame y) a m) (Solution.bound k) W := by
  rw [← cellRows_map]
  exact rowCuts_iff_ambientCuts (rowSpans_cellRows y a m) W

/-- A single row array over the original ring works at every field point. -/
theorem specialize_cellRows (y : ι × Fin n × Fin n → A) (a : ι → Fin k → ℕ) (m : ℕ)
    (f : A →+* L) :
    RowSpans (cellFrame (f ∘ y)) a m (fun z i j => f (cellRows y a m z i j)) := by
  rw [cellRows_map]
  exact rowSpans_cellRows _ _ _

end ThreePlane.Bridge

