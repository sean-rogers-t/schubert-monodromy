module

public import ThreeBridge.RowsUniversal
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Lower unitriangular representatives over a commutative ring

To construct column j use the first j + 1 rows of Z completed by
the trailing rows of the identity. Invertibility of their determinant
can be tested on specializations where Z is lower unitriangular.
The representative agrees with Z on each such specialization, including
over nonreduced rings.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Matrix

variable {D A : Type} [CommRing D] [CommRing A] {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) D)

namespace Lower

/-- Leading rows of Z followed by the remaining identity rows. -/
def prefixRows (j : Fin n) : Matrix (Fin n) (Fin n) D :=
  Matrix.of fun i r => if i ≤ j then Z i r else (1 : Matrix (Fin n) (Fin n) D) i r

theorem prefixRows_map (f : D →+* A) (j : Fin n) :
    f.mapMatrix (prefixRows Z j) = prefixRows (f.mapMatrix Z) j := by
  ext i r
  by_cases h : i ≤ j
  · simp only [RingHom.mapMatrix_apply, map_apply, prefixRows, of_apply, ite_eq_left h]
  simp only [RingHom.mapMatrix_apply, map_apply, prefixRows, of_apply, ite_eq_right h]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) A => M i r) (map_one f.mapMatrix)

theorem prefixRows_det (hl : Z.IsLowerTriangular) (hd : ∀ i, Z i i = 1) (j : Fin n) :
    (prefixRows Z j).det = 1 := by
  have hp : (prefixRows Z j).IsLowerTriangular := by
    intro i r hir
    have h : i < r := hir
    simp only [prefixRows, of_apply, hl hir, one_apply_ne h.ne, ite_self]
  rw [det_of_isLowerTriangular _ hp]
  exact Finset.prod_eq_one fun i _ => by simp [prefixRows, hd]

theorem prefixRows_col (hl : Z.IsLowerTriangular) (hd : ∀ i, Z i i = 1) (j i : Fin n) :
    prefixRows Z j i j = (1 : Matrix (Fin n) (Fin n) D) i j := by
  rw [prefixRows, of_apply]
  split
  next h =>
    rcases h.eq_or_lt with rfl | h
    · rw [hd, one_apply_eq]
    exact (hl h).trans (one_apply_ne h.ne).symm
  rfl

/-- The j-th column solves the system with right hand side e_j. -/
def columns : Matrix (Fin n) (Fin n) D := Matrix.of fun i j => (prefixRows Z j)⁻¹ i j

variable (hu : ∀ j, IsUnit (prefixRows Z j).det)

include hu in
theorem columns_spec (i j : Fin n) :
    (if i ≤ j then (Z * columns Z) i j else columns Z i j) =
      (1 : Matrix (Fin n) (Fin n) D) i j := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) D => M i j)
    (mul_nonsing_inv (prefixRows Z j) (hu j))
  change (prefixRows Z j * (prefixRows Z j)⁻¹) i j = _ at h
  split
  next hle =>
    rw [← h, Matrix.mul_apply, Matrix.mul_apply]
    simp only [prefixRows, of_apply, ite_eq_left hle, columns]
  next hle =>
    rw [← h, ← Matrix.one_mul (columns Z), Matrix.mul_apply, Matrix.mul_apply]
    simp only [prefixRows, of_apply, ite_eq_right hle, columns]

include hu in
theorem columns_map (f : D →+* A) (hl : (f.mapMatrix Z).IsLowerTriangular)
    (hd : ∀ i, (f.mapMatrix Z) i i = 1) : f.mapMatrix (columns Z) = 1 := by
  ext i j
  have hi : f.mapMatrix ((prefixRows Z j)⁻¹) * f.mapMatrix (prefixRows Z j) = 1 := by
    rw [← map_mul, nonsing_inv_mul _ (hu j), map_one]
  calc
    _ = (f.mapMatrix ((prefixRows Z j)⁻¹) * (1 : Matrix (Fin n) (Fin n) A)) i j := by rw [Matrix.mul_one]; rfl
    _ = (f.mapMatrix ((prefixRows Z j)⁻¹) * f.mapMatrix (prefixRows Z j)) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply, prefixRows_map]
      simp only [prefixRows_col _ hl hd]
    _ = _ := by rw [hi]

end Lower

open Lower

/-- A lower unitriangular representative of the same flag, with the
prescribed behavior at every lower unitriangular test. -/
theorem exists_lower (_hZ : IsUnit Z)
    (h : ∀ d : D, (∀ (A : Type) [CommRing A] (f : D →+* A),
      (f.mapMatrix Z).IsLowerTriangular → (∀ i, (f.mapMatrix Z) i i = 1) → IsUnit (f d)) →
        IsUnit d) :
    ∃ L : Matrix (Fin n) (Fin n) D, L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
      (L.adjugate * Z).IsUpperTriangular ∧ ∀ (A : Type) [CommRing A] (f : D →+* A),
        (f.mapMatrix Z).IsLowerTriangular → (∀ i, (f.mapMatrix Z) i i = 1) →
          f.mapMatrix L = f.mapMatrix Z := by
  have hu (j) : IsUnit (prefixRows Z j).det := by
    apply h
    intro A _ f hl hd
    rw [RingHom.map_det, prefixRows_map, prefixRows_det _ hl hd]
    exact isUnit_one
  let T := columns Z
  let L := Z * T
  have hl : L.IsLowerTriangular := by
    intro i j hij
    have lt : i < j := hij
    have he := columns_spec Z hu i j
    rw [ite_eq_left lt.le, one_apply_ne lt.ne] at he
    exact he
  have hd : ∀ i, L i i = 1 := by
    intro i
    have he := columns_spec Z hu i i
    rw [ite_eq_left le_rfl, one_apply_eq] at he
    exact he
  refine ⟨L, hl, hd, ?_, ?_⟩
  · have ht : T.IsUpperTriangular := by
      intro i j hij
      have lt : j < i := hij
      have he := columns_spec Z hu i j
      rw [ite_eq_right lt.not_ge, one_apply_ne lt.ne'] at he
      exact he
    have hdet : L.det = 1 := by rw [det_of_isLowerTriangular _ hl]; simp [hd]
    have he : L.adjugate * Z * T = 1 := by
      rw [Matrix.mul_assoc, show Z * T = L from rfl, adjugate_mul, hdet, one_smul]
    let : Invertible T := invertibleOfLeftInverse _ _ he
    rw [← Matrix.inv_eq_left_inv he]
    exact blockTriangular_inv_of_blockTriangular ht
  intro A _ f hl' hd'
  change f.mapMatrix (Z * columns Z) = _
  rw [map_mul, columns_map Z hu f hl' hd', Matrix.mul_one]

end ThreePlane.Bridge
