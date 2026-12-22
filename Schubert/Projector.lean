module

public import Schubert.Stacked
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Polynomial parametrization of the column relations

For a matrix `V` of marks, we want a family of matrices `U` satisfying
`V * U = 0`. The adjugate formula is polynomial even when `V * C` is
singular. At a spanning configuration we can choose a right inverse `C`,
and then every relation is fixed by the formula.
-/

namespace Schubert.Param

open Matrix

variable {α β ι R S : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
  [CommRing R] [CommRing S]

/-- Clear the determinant denominator in the projection along `C`. -/
def project (V : Matrix α ι R) (C : Matrix ι α R) (W : Matrix ι β R) : Matrix ι β R :=
  (V * C).det • W - C * (V * C).adjugate * (V * W)

/-- Every output column is annihilated by the mark matrix. -/
theorem project_relation (V : Matrix α ι R) (C : Matrix ι α R) (W : Matrix ι β R) :
    V * project V C W = 0 := by
  rw [project, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc V _ (V * W),
    ← Matrix.mul_assoc V C, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, sub_self]

/-- A right inverse makes the projection the identity on the relation space. -/
theorem project_fixed (V : Matrix α ι R) (C : Matrix ι α R) (W : Matrix ι β R)
    (right : V * C = 1) (rel : V * W = 0) : project V C W = W := by
  rw [project, right, rel, Matrix.det_one, one_smul, Matrix.mul_zero, sub_zero]

/-- The same formula works before and after specializing the parameters. -/
theorem map_project (φ : R →+* S) (V : Matrix α ι R) (C : Matrix ι α R)
    (W : Matrix ι β R) :
    (project V C W).map φ = project (V.map φ) (C.map φ) (W.map φ) := by
  have hadj : (V * C).adjugate.map φ = ((V * C).map φ).adjugate :=
    φ.map_adjugate (V * C)
  simp only [project, Matrix.map_sub φ (map_sub φ), Matrix.map_smul' φ _ _ (map_mul φ),
    φ.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hadj]

/-- Spanning by all marked vectors supplies a section of the mark matrix. -/
theorem exists_section {K : Type*} [Field K] (v : ι → α → K)
    (h : LinearMap.range (Stacked.marks v Finset.univ) = ⊤) :
    ∃ C : Matrix ι α K, (Matrix.of fun t i => v i t) * C = 1 := by
  let V : Matrix α ι K := Matrix.of fun t i => v i t
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mp
  change Function.Surjective V.mulVecLin
  rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin]
  rw [Stacked.marks, Fintype.range_linearCombination] at h
  apply top_unique
  rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.val, rfl⟩

end Schubert.Param
