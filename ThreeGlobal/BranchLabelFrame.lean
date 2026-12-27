module

public import ThreeGlobal.BranchLabelParallel
public import ThreeGlobal.BranchLabelExact

/-!
# Exact sequence in block graph coordinates
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile


open MvPolynomial ThreePlane.Cover PacketChart Branch Residual

namespace Block.Chart

variable {K L R ι : Type} [Field K] [Field L] [Algebra K L] [CommRing R]
    {n : ℕ} {d : ArmVertex ι n → ℕ} {r : VectorZ ι n}
    (g : Chart K d r)


open ThreePlane.Affine Obstruction

def left (v : ArmVertex ι n) : Fin (g.size true v) ≃ g.Dom v := (Fintype.equivFin _).symm
def right (v : ArmVertex ι n) : Fin (g.size false v) ≃ g.Cod v := (Fintype.equivFin _).symm

variable (x : g.Slot → L)

def incl : VertexMaps (g.size true) d L := fun v =>
  ((g.gauge v).ofChart L * graphColumns (g.gr x v)).submatrix id (g.left v)

def retract : VertexMaps d (g.size true) L := fun v =>
  (fromCols (1 : Matrix (g.Dom v) (g.Dom v) L) (0 : Matrix (g.Dom v) (g.Cod v) L) *
    (g.gauge v).toChart L).submatrix (g.left v) id

def push : VertexMaps (g.size false) d L := fun v =>
  ((g.gauge v).ofChart L *
    fromRows (0 : Matrix (g.Dom v) (g.Cod v) L) (1 : Matrix (g.Cod v) (g.Cod v) L)).submatrix id (g.right v)

def project : VertexMaps d (g.size false) L := fun v =>
  (graphRows (g.gr x v) * (g.gauge v).toChart L).submatrix (g.right v) id

theorem retract_incl (v) : g.retract (L := L) v * g.incl x v = 1 := by
  rw [retract,incl,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.mul_assoc,← Matrix.mul_assoc ((g.gauge v).toChart L),Gauge.to_of,
    Matrix.one_mul,graphColumns_split,submatrix_one_equiv]

theorem project_push (v) : g.project x v * g.push (L := L) v = 1 := by
  rw [project,push,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.mul_assoc,← Matrix.mul_assoc ((g.gauge v).toChart L),Gauge.to_of,
    Matrix.one_mul,graphRows,fromCols_mul_fromRows, Matrix.mul_zero,zero_add,
    Matrix.one_mul,submatrix_one_equiv]

theorem project_incl (v) : g.project x v * g.incl x v = 0 := by
  rw [project,incl,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.mul_assoc,← Matrix.mul_assoc ((g.gauge v).toChart L),Gauge.to_of,
    Matrix.one_mul,graphRows,graphColumns,fromCols_mul_fromRows, Matrix.mul_one,
    Matrix.one_mul,neg_add_cancel]
  rfl

private theorem split_one {v : Vertex} (Y : Matrix v.Cod v.Dom L) :
    graphColumns Y * fromCols 1 (0 : Matrix v.Dom v.Cod L) +
      fromRows (0 : Matrix v.Dom v.Cod L) 1 * graphRows Y = 1 := by
  rw [graphColumns,graphRows,fromRows_mul_fromCols,fromRows_mul_fromCols]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

theorem incl_project (v) : g.incl x v * g.retract (L := L) v +
    g.push (L := L) v * g.project x v = 1 := by
  rw [incl,retract,push,project,submatrix_mul_equiv,submatrix_mul_equiv,
    submatrix_id_id,submatrix_id_id,Matrix.mul_assoc,Matrix.mul_assoc ((g.gauge v).ofChart L),
    ← Matrix.mul_add,← Matrix.mul_assoc (graphColumns _),← Matrix.mul_assoc (fromRows _ _),← Matrix.add_mul,
    split_one,Matrix.one_mul,Gauge.of_to]

end Block.Chart

end ThreePlane.Exchange
