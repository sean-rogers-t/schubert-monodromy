module

public import ThreeGlobal.BranchLabelFrame

/-!
# The two selected families are exactly the subobject and quotient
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


open Obstruction ThreePlane.Affine

def family (x : g.Slot → L) (w : Bool) : Family (g.size w) L :=
  fun b => Matrix.of fun i j => x (g.pick w ⟨b,i,j⟩)

variable (x : g.Slot → L)

theorem incl_move (b : ArmArrow ι n) :
    g.outer x b * g.incl x (armSource b) =
      g.incl x (armTarget b) * g.family x true b := by
  let u := g.gauge (armSource b)
  let v := g.gauge (armTarget b)
  let M := g.outer x b
  let A := g.gr x (armSource b)
  let B := g.gr x (armTarget b)
  have act : u.arrow v M * graphColumns A = graphColumns B * (g.parts x b).U := by
    rw [show u.arrow v M = _ from g.framed_glue x b]
    simp only [A,B,glue,graphColumns,fromBlocks_mul_fromRows,fromRows_mul,
      Matrix.mul_one,Matrix.one_mul,sub_add_cancel]
  have he : M * (u.ofChart L * graphColumns A) =
      v.ofChart L * graphColumns B * (g.parts x b).U := by
    rw [Matrix.mul_assoc (v.ofChart L),← act,Gauge.arrow]
    simp only [← Matrix.mul_assoc,Gauge.of_to,Matrix.one_mul]
  rw [show g.family x true b = (g.parts x b).U.submatrix
    (g.left (armTarget b)) (g.left (armSource b)) from rfl,incl,incl,submatrix_mul_equiv,← he]
  exact (Matrix.submatrix_mul M (u.ofChart L * graphColumns A) id id
    (g.left (armSource b)) Function.bijective_id).symm

theorem project_move (b : ArmArrow ι n) :
    g.project x (armTarget b) * g.outer x b =
      g.family x false b * g.project x (armSource b) := by
  let u := g.gauge (armSource b)
  let v := g.gauge (armTarget b)
  let M := g.outer x b
  let A := g.gr x (armSource b)
  let B := g.gr x (armTarget b)
  have act : graphRows B * u.arrow v M = (g.parts x b).W * graphRows A := by
    rw [show u.arrow v M = _ from g.framed_glue x b]
    simp only [A,B,glue,graphRows,fromCols_mul_fromBlocks,mul_fromCols,Matrix.one_mul,
      Matrix.mul_one,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_assoc]
    congr 1 <;> abel
  have he : graphRows B * v.toChart L * M =
      (g.parts x b).W * (graphRows A * u.toChart L) := by
    rw [← Matrix.mul_assoc,← act,Gauge.arrow]
    simp only [Matrix.mul_assoc,Gauge.of_to,Matrix.mul_one]
  rw [show g.family x false b = (g.parts x b).W.submatrix
    (g.right (armTarget b)) (g.right (armSource b)) from rfl,project,project,submatrix_mul_equiv,← he]
  exact (Matrix.submatrix_mul (graphRows B * v.toChart L) M (g.right (armTarget b))
    id id Function.bijective_id).symm

def sequence : Decomposition (g.outer x) (g.size true) (g.size false) where
  i := g.incl x
  p := g.retract
  j := g.push
  q := g.project x
  first := g.retract_incl x
  second := g.project_push x
  zero := g.project_incl x
  total := g.incl_project x
  lower e := by
    rw [Matrix.mul_assoc,g.incl_move,← Matrix.mul_assoc,project_incl,Matrix.zero_mul]

theorem seq_sub : (g.sequence x).sub = g.family x true := by
  funext e
  change g.retract (L := L) _ * g.outer x e * g.incl x _ = _
  rw [Matrix.mul_assoc,incl_move,← Matrix.mul_assoc,retract_incl,Matrix.one_mul]

theorem seq_quot : (g.sequence x).quot = g.family x false := by
  funext e
  change g.project x _ * g.outer x e * g.push (L := L) _ = _
  rw [project_move,Matrix.mul_assoc,project_push,Matrix.mul_one]

end Block.Chart

end ThreePlane.Exchange
