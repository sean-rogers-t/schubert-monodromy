module

public import ThreeGlobal.PairBlocksGraph
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Fixed changes of ambient coordinates for graph charts

The chosen matrices have entries over the constant field even when
the prescribed pair has a larger residue field. They therefore act
on graph planes and arrow matrices over every test algebra.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix ThreePlane.Affine

/-- A constant coordinate system placing the chosen graph and pivot
indices in the ambient space of a vertex. -/
structure Gauge (K : Type) [Field K] (t h : ℕ) where
  vertex : Vertex
  size : Fintype.card vertex.Dom = h
  front : Matrix vertex.Amb (Fin t) K
  back : Matrix (Fin t) vertex.Amb K
  fb : front * back = 1
  bf : back * front = 1

namespace Gauge

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {t h u k : ℕ} (g : Gauge K t h) (l : Gauge K u k)

/-- The two coordinate matrices after extending the constants. -/
def toChart (A : Type) [CommRing A] [Algebra K A] : Matrix g.vertex.Amb (Fin t) A :=
  g.front.map (algebraMap K A)

def ofChart (A : Type) [CommRing A] [Algebra K A] : Matrix (Fin t) g.vertex.Amb A :=
  g.back.map (algebraMap K A)

theorem to_of (A : Type) [CommRing A] [Algebra K A] :
    g.toChart A * g.ofChart A = 1 := by
  rw [toChart, ofChart, ← Matrix.map_mul, g.fb, Matrix.map_one _ (map_zero _) (map_one _)]

theorem of_to (A : Type) [CommRing A] [Algebra K A] :
    g.ofChart A * g.toChart A = 1 := by
  rw [ofChart, toChart, ← Matrix.map_mul, g.bf, Matrix.map_one _ (map_zero _) (map_one _)]

theorem toChart_map (f : A →ₐ[K] B) : (g.toChart A).map f = g.toChart B :=
  Matrix.ext fun _ _ => f.commutes _

theorem ofChart_map (f : A →ₐ[K] B) : (g.ofChart A).map f = g.ofChart B :=
  Matrix.ext fun _ _ => f.commutes _

def arrow (M : Matrix (Fin u) (Fin t) A) : Matrix l.vertex.Amb g.vertex.Amb A :=
  l.toChart A * M * g.ofChart A

def unarrow (M : Matrix l.vertex.Amb g.vertex.Amb A) : Matrix (Fin u) (Fin t) A :=
  l.ofChart A * M * g.toChart A

theorem arrow_map (M : Matrix (Fin u) (Fin t) A) (f : A →ₐ[K] B) :
    g.arrow l (M.map f) = (g.arrow l M).map f := by
  rw [arrow, arrow, Matrix.map_mul, Matrix.map_mul, toChart_map, ofChart_map]

theorem unarrow_map (M : Matrix l.vertex.Amb g.vertex.Amb A) (f : A →ₐ[K] B) :
    g.unarrow l (M.map f) = (g.unarrow l M).map f := by
  rw [unarrow, unarrow, Matrix.map_mul, Matrix.map_mul, toChart_map, ofChart_map]

theorem arrow_unarrow (M : Matrix l.vertex.Amb g.vertex.Amb A) :
    g.arrow l (g.unarrow l M) = M := by
  rw [arrow, unarrow, ← Matrix.mul_assoc, ← Matrix.mul_assoc, to_of, Matrix.one_mul,
    Matrix.mul_assoc, to_of, Matrix.mul_one]

theorem unarrow_arrow (M : Matrix (Fin u) (Fin t) A) : g.unarrow l (g.arrow l M) = M := by
  rw [unarrow, arrow, ← Matrix.mul_assoc, ← Matrix.mul_assoc, of_to, Matrix.one_mul,
    Matrix.mul_assoc, of_to, Matrix.mul_one]

/-- The actual submodule in the given ambient coordinates. -/
def plane (X : Matrix g.vertex.Cod g.vertex.Dom A) : Submodule A (Fin t → A) :=
  (g.ofChart A * graphColumns X).mulVecLin.range

/-- A pair in the designated graph chart with pivot of full reference rank. -/
structure At (g : Gauge K t h) (H P : Submodule L (Fin t → L)) where
  patch : Patch g.vertex L
  left : g.plane patch.X = H
  right : g.plane (patch.X + patch.Y) = P
  rank : patch.Y.rank ≤ Fintype.card g.vertex.P

end Gauge

end ThreePlane.Pair
