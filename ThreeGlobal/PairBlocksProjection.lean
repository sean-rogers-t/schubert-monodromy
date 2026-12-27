module

public import ThreeGlobal.PairBlocksGaugeLift
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Simultaneous graph coordinates over the constant field

A product of three determinants cuts out a common graph chart.
Even for planes defined over an extension field, an infinite field
of constants supplies a point off these determinant hypersurfaces.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix MvPolynomial

variable {K L I J T : Type} [Field K] [Field L] [Algebra K L]
    [Fintype I] [Fintype J] [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq T]


/-- An infinite field of constants is Zariski dense in a finite-dimensional
affine space over any field extension. A polynomial only uses finitely many
variables, so no finiteness hypothesis on the indexing type is necessary. -/
theorem nonvanishing_constants (K : Type) [Field K] [Infinite K] [Algebra K L]
    {σ : Type} {p : MvPolynomial σ L} (hp : p ≠ 0) :
    ∃ v : σ → K, eval (algebraMap K L ∘ v) p ≠ 0 := by
  by_contra! hz
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap K L))
    (fun _ => Set.infinite_range_of_injective (algebraMap K L).injective)
  intro x hx
  have hs (i : σ) : ∃ v : K, algebraMap K L v = x i := hx i (Set.mem_univ i)
  choose v hv using hs
  rw [show x = algebraMap K L ∘ v from (funext hv).symm, hz, map_zero]

/-- Simultaneous invertible coordinate projections for two split frames.
The change of coordinates is defined over the base field. -/
theorem common_matrix (K : Type) [Field K] [Infinite K] [Algebra K L]
    (e : I ⊕ J ≃ T) (A B : Matrix T I L) (D E : Matrix I T L)
    (ha : D * A = 1) (hb : E * B = 1) :
    ∃ (M : Matrix (I ⊕ J) T K) (N : Matrix T (I ⊕ J) K),
      M * N = 1 ∧ N * M = 1 ∧ IsUnit (M.map (algebraMap K L) * A).toRows₁ ∧
      IsUnit (M.map (algebraMap K L) * B).toRows₁ := by
  let U := Matrix.mvPolynomialX (I ⊕ J) T L
  let ev (M : Matrix (I ⊕ J) T L) := eval (fun ij : (I ⊕ J) × T => M ij.1 ij.2)
  let p := (U.submatrix e.symm id).det
  let q (A : Matrix T I L) := (U.toRows₁ * A.map MvPolynomial.C).det
  have eu (M : Matrix (I ⊕ J) T L) : U.map (ev M) = M :=
    Matrix.ext fun i j => eval_X (i,j)
  have ep (M : Matrix (I ⊕ J) T L) : ev M p = (M.submatrix e.symm id).det := by
    unfold p
    rw [RingHom.map_det_submatrix, eu]
  have eq (M : Matrix (I ⊕ J) T L) (A : Matrix T I L) :
      ev M (q A) = (M.toRows₁ * A).det := by
    have hc : (A.map MvPolynomial.C).map (ev M) = A := Matrix.ext fun _ _ => eval_C _
    have hu : U.toRows₁.map (ev M) = M.toRows₁ := congrArg Matrix.toRows₁ (eu M)
    unfold q
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hu, hc]
  have hp : p ≠ 0 := by
    intro h
    have h' := ep ((1 : Matrix T T L).submatrix e id)
    rw [h, map_zero, submatrix_submatrix, Equiv.self_comp_symm, Function.id_comp, submatrix_id_id,
      det_one] at h'
    exact zero_ne_one h'
  have hq (A : Matrix T I L) (D : Matrix I T L) (hd : D * A = 1) : q A ≠ 0 := by
    intro h
    have h' := eq (fromRows D 0) A
    rw [h, map_zero, toRows₁_fromRows, hd, det_one] at h'
    exact zero_ne_one h'
  obtain ⟨v,hv⟩ := nonvanishing_constants K
    (mul_ne_zero (mul_ne_zero hp (hq A D ha)) (hq B E hb))
  let M := Matrix.of fun i j => v (i,j)
  let W := M.map (algebraMap K L)
  change ev W (p * q A * q B) ≠ 0 at hv
  rw [map_mul, map_mul, ep, eq, eq, mul_ne_zero_iff, mul_ne_zero_iff] at hv
  let V := M.submatrix e.symm id
  have hi : IsUnit V.det := by
    rw [isUnit_iff_ne_zero]
    intro h
    apply hv.1.1
    change ((M.map (algebraMap K L)).submatrix e.symm id).det = 0
    rw [← RingHom.map_det_submatrix, h, map_zero]
  have hm : V.submatrix e id = M := by
    unfold V
    rw [submatrix_submatrix, Equiv.symm_comp_self, Function.id_comp, submatrix_id_id]
  refine ⟨M, (V⁻¹).submatrix id e, ?_, ?_, ?_, ?_⟩
  · conv => lhs; lhs; rw [← hm]
    rw [← Matrix.submatrix_mul V V⁻¹ e id e Function.bijective_id,
      Matrix.mul_nonsing_inv V hi, submatrix_one_equiv]
  · conv => lhs; rhs; rw [← hm]
    rw [submatrix_mul_equiv, Matrix.nonsing_inv_mul V hi, submatrix_id_id]
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hv.1.2
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hv.2

end ThreePlane.Pair
