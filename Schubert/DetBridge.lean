module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Comparing an augmented determinant with the determinant on the kernel

The rows of C annihilate the equation columns B, and the rows of D give
a section. In these rows the augmented matrix becomes block triangular.
The determinant comparison works over the coordinate ring of a chart.
-/

namespace Schubert.DetBridge

open Matrix

variable {R I H J : Type*} [CommRing R] [Fintype I] [Fintype H] [Fintype J]
  [DecidableEq H] [DecidableEq J]
  (e : I ≃ H ⊕ J) (A : Matrix I H R) (B : Matrix I J R)
  (C : Matrix H I R) (D : Matrix J I R)

/-- Eliminate the equation columns by the kernel and section identities. -/
theorem det_product (hC : C * B = 0) (hD : D * B = 1) :
    (fromRows C D * fromCols A B).det = (C * A).det := by
  rw [fromRows_mul_fromCols, hC, hD, det_fromBlocks_zero₁₂, det_one, mul_one]

variable [DecidableEq I]

/-- Reindex both square matrices consistently so the permutation signs cancel. -/
theorem det_reindexed (hC : C * B = 0) (hD : D * B = 1) :
    (reindex e.symm (Equiv.refl I) (fromRows C D)).det *
      (reindex (Equiv.refl I) e.symm (fromCols A B)).det = (C * A).det := by
  have product :
      reindex e.symm (Equiv.refl I) (fromRows C D) *
      reindex (Equiv.refl I) e.symm (fromCols A B) =
      reindex e.symm e.symm (fromRows C D * fromCols A B) :=
    submatrix_mul_equiv (fromRows C D) (fromCols A B) e (Equiv.refl I) e
  rw [← det_mul, product, det_reindex_self, det_product A B C D hC hD]

/-- A change of basis over the ring preserves the determinant up to a unit. -/
theorem associated (hC : C * B = 0) (hD : D * B = 1)
    (unit : IsUnit (reindex e.symm (Equiv.refl I) (fromRows C D))) :
    Associated (reindex (Equiv.refl I) e.symm (fromCols A B)).det (C * A).det := by
  rw [← det_reindexed e A B C D hC hD, mul_comm]
  exact associated_mul_unit_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp unit)

end Schubert.DetBridge
