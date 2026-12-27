module

public import ThreeGlobal.PairBlocksGraph

/-!
# Pivot coordinates for a difference of graph matrices

Only the selected minor is required to be a unit. The Schur complement
remains a free matrix here, allowing the rank to change.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix

/-- Free vertex coordinates on the open where the leading minor of
the graph difference is invertible. -/
@[ext] structure Coordinates (i : Vertex) (R : Type) [CommRing R] where
  X : Matrix i.Cod i.Dom R
  D : (Matrix i.P i.P R)ˣ
  E : Matrix i.P i.H R
  F : Matrix i.Q i.P R
  Z : Matrix i.Q i.H R

variable {i j : Vertex} {R S : Type} [CommRing R] [CommRing S]

def Coordinates.map (f : R →+* S) (x : Coordinates i R) : Coordinates i S :=
  ⟨x.X.map f, Units.map f.mapMatrix.toMonoidHom x.D, x.E.map f, x.F.map f, x.Z.map f⟩

/-- Separate out the Schur complement at the selected pivot. -/
def Patch.coordinates (x : Patch i R) : Coordinates i R :=
  ⟨x.X, x.pivot.unit, x.Y.toBlocks₁₂, x.Y.toBlocks₂₁,
    x.Y.toBlocks₂₂ - x.Y.toBlocks₂₁ * (↑(x.pivot.unit⁻¹) : Matrix i.P i.P R) * x.Y.toBlocks₁₂⟩

def Coordinates.patch (x : Coordinates i R) : Patch i R :=
  ⟨x.X, fromBlocks (↑x.D) x.E x.F (x.Z + x.F * (↑(x.D⁻¹) : Matrix i.P i.P R) * x.E),
    x.D.isUnit⟩

theorem Patch.patch_coordinates (x : Patch i R) : x.coordinates.patch = x := by
  apply Patch.ext
  · rfl
  · simp only [coordinates, Coordinates.patch, IsUnit.unit_spec, sub_add_cancel, fromBlocks_toBlocks]

theorem Coordinates.coordinates_patch (x : Coordinates i R) : x.patch.coordinates = x := by
  have hd : x.patch.pivot.unit = x.D := Units.ext rfl
  apply Coordinates.ext
  · rfl
  · exact hd
  · rfl
  · rfl
  · dsimp only [Patch.coordinates]
    rw [hd]
    simp [patch]

def coordinatesEquiv (i : Vertex) (R : Type) [CommRing R] : Patch i R ≃ Coordinates i R where
  toFun := Patch.coordinates
  invFun := Coordinates.patch
  left_inv := Patch.patch_coordinates
  right_inv := Coordinates.coordinates_patch

theorem Coordinates.patch_map (x : Coordinates i R) (f : R →+* S) :
    (x.map f).patch = x.patch.map f := by
  apply Patch.ext
  · rfl
  · simp only [map, patch, Patch.map, fromBlocks_map, Matrix.map_add _ (map_add f), Matrix.map_mul]
    rfl

theorem Patch.coordinates_map (x : Patch i R) (f : R →+* S) :
    (x.map f).coordinates = x.coordinates.map f := by
  apply (coordinatesEquiv i S).symm.injective
  change (x.map f).coordinates.patch = (x.coordinates.map f).patch
  rw [patch_coordinates, Coordinates.patch_map, patch_coordinates]

namespace Coordinates

variable (x : Coordinates i R)

/-- The reduced graph difference has identity pivot and Schur complement Z. -/
def diagonal : Matrix i.Cod i.Dom R := fromBlocks 1 0 0 x.Z

/-- Left and right triangular factors in the pivot decomposition. -/
def left : Matrix i.Cod i.Cod R := fromBlocks (↑x.D) 0 x.F 1
def leftInv : Matrix i.Cod i.Cod R :=
  fromBlocks (↑(x.D⁻¹)) 0 (-(x.F * (↑(x.D⁻¹) : Matrix i.P i.P R))) 1
def right : Matrix i.Dom i.Dom R := fromBlocks 1 ((↑(x.D⁻¹) : Matrix i.P i.P R) * x.E) 0 1
def rightInv : Matrix i.Dom i.Dom R := fromBlocks 1 (-((↑(x.D⁻¹) : Matrix i.P i.P R) * x.E)) 0 1

theorem left_leftInv : x.left * x.leftInv = 1 := by
  simp [left, leftInv, fromBlocks_multiply, fromBlocks_one]

theorem leftInv_left : x.leftInv * x.left = 1 := by
  simp [left, leftInv, fromBlocks_multiply, Matrix.neg_mul, Matrix.mul_assoc, fromBlocks_one]

theorem right_rightInv : x.right * x.rightInv = 1 := by
  simp [right, rightInv, fromBlocks_multiply, fromBlocks_one]

theorem rightInv_right : x.rightInv * x.right = 1 := by
  simp [right, rightInv, fromBlocks_multiply, fromBlocks_one]

theorem factor : x.patch.Y = x.left * x.diagonal * x.right := by
  simp [patch, left, diagonal, right, fromBlocks_multiply, ← Matrix.mul_assoc, add_comm]

theorem normalize : x.leftInv * x.patch.Y * x.rightInv = x.diagonal := by
  rw [factor, ← Matrix.mul_assoc x.leftInv, ← Matrix.mul_assoc, leftInv_left, Matrix.one_mul,
    Matrix.mul_assoc, right_rightInv, Matrix.mul_one]

theorem left_map (f : R →+* S) : (x.map f).left = x.left.map f := by
  simp only [map, left, fromBlocks_map, Matrix.map_zero _ (map_zero f),
    Matrix.map_one _ (map_zero f) (map_one f)]
  rfl

theorem leftInv_map (f : R →+* S) : (x.map f).leftInv = x.leftInv.map f := by
  simp only [map, leftInv, fromBlocks_map, Matrix.map_zero _ (map_zero f),
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_neg _ (map_neg f), Matrix.map_mul]
  rfl

theorem right_map (f : R →+* S) : (x.map f).right = x.right.map f := by
  simp only [map, right, fromBlocks_map, Matrix.map_zero _ (map_zero f),
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_mul]
  rfl

theorem rightInv_map (f : R →+* S) : (x.map f).rightInv = x.rightInv.map f := by
  simp only [map, rightInv, fromBlocks_map, Matrix.map_zero _ (map_zero f),
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_neg _ (map_neg f), Matrix.map_mul]
  rfl

end Coordinates

end ThreePlane.Pair
