module

public import ThreeGlobal.ExchangeLRJointCoordinate
public import ThreeGlobal.ExchangeLRJointTransfer
public import ThreeGlobal.ExchangeJacobianCode

/-!
# An integer polynomial parametrization of mixed pairs

Each arrow has independent free entries at exactly the coordinates
permitted by both support conditions. An arbitrary basis change at every
vertex transports all incident arrows at once. At a source we use the
adjugate, absorbing the nonzero determinant into the free entries.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Joint

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Compute Matrix
open ThreePlane.Compute.Jacobian MvPolynomial

variable {K L ι : Type} [Field K] [Field L] {n : ℕ}

def leftAt (l : VectorZ ι n) (v : ArmVertex ι n) := leftIndex (l v).toNat

def rightAt (l r d : VectorZ ι n) (v : ArmVertex ι n) :=
  right (l v).toNat (r v).toNat (d v).toNat

variable (l r d : VectorZ ι n)

def allowed (t : Entry ι n) : Prop :=
  (leftAt l (armSource t.1) t.2.2.val → leftAt l (armTarget t.1) t.2.1.val) ∧
  (rightAt l r d (armSource t.1) t.2.2.val → rightAt l r d (armTarget t.1) t.2.1.val)

instance (t : Entry ι n) : Decidable (allowed l r d t) := by
  unfold allowed leftAt rightAt right leftIndex
  infer_instance

theorem allowed_iff (b : ArmArrow ι n)
    (M : Matrix (Fin (armDim (armTarget b))) (Fin (armDim (armSource b))) L) :
    (∀ i j, M i j ≠ 0 → allowed l r d ⟨b,i,j⟩) ↔
      Carries M (first l L (armSource b)) (first l L (armTarget b)) ∧
      Carries M (second l r d L (armSource b)) (second l r d L (armTarget b)) := by
  unfold first second
  rw [coordinate_iff,coordinate_iff]
  exact ⟨fun h => ⟨fun i j hij => (h i j hij).1,fun i j hij => (h i j hij).2⟩,
    fun ⟨a,c⟩ i j hij => ⟨a i j hij,c i j hij⟩⟩

def sparse (b : ArmArrow ι n) :
    Matrix (Fin (armDim (armTarget b))) (Fin (armDim (armSource b))) (Expr (Vars ι n)) :=
  Matrix.of fun i j => if allowed l r d ⟨b,i,j⟩ then .par (.inr ⟨b,i,j⟩) else 0

def motion (t : Entry ι n) : Expr (Vars ι n) :=
  product (product (basis (armTarget t.1)) (sparse l r d t.1))
    (adj (basis (armSource t.1))) t.2.1 t.2.2

def invert (v : ArmVertex ι n) : Expr (Vars ι n) := Term.det (basis v)

section
variable {R : Type} [CommRing R] (x : Vars ι n → R)

def block (b : ArmArrow ι n) :
    Matrix (Fin (armDim (armTarget b))) (Fin (armDim (armSource b))) R :=
  Matrix.of fun i j => if allowed l r d ⟨b,i,j⟩ then x (.inr ⟨b,i,j⟩) else 0

theorem eval_motion (t : Entry ι n) :
    (motion l r d t).eval x Empty.elim =
      (vertexMatrix x (armTarget t.1) * block l r d x t.1 *
        (vertexMatrix x (armSource t.1)).adjugate) t.2.1 t.2.2 := by
  have eq (b : ArmArrow ι n) :
      (sparse l r d b).map (Term.eval x Empty.elim) = block l r d x b := by
    ext i j
    by_cases ha : allowed l r d ⟨b,i,j⟩ <;> simp [sparse,block,ha]
  change ((product (product (basis (armTarget t.1)) (sparse l r d t.1))
    (adj (basis (armSource t.1)))).map (Term.eval x Empty.elim)) t.2.1 t.2.2 = _
  rw [map_product,map_product,map_adj,map_basis,map_basis,eq]

theorem eval_invert (v : ArmVertex ι n) :
    (invert v).eval x Empty.elim = (vertexMatrix x v).det := by
  rw [invert,Term.eval_det,map_basis]

end

def Represents (ar : ι → Arrows n L) (x : Vars ι n → L) : Prop :=
  (∀ b, vertexMatrix x (armTarget b) * block l r d x b *
    (vertexMatrix x (armSource b)).adjugate = matrixOf ar b) ∧
  ∀ v, IsUnit (vertexMatrix x v)

variable [Fintype ι] [Encodable ι] [DecidableEq ι]

/-- A bounded test for any two prescribed ranks and their exact intersection. -/
def pair : Bool :=
  decide (∀ v, feasible l r d v) && rowFull (matrix (motion l r d))

theorem pair_iff_represents [CharZero K] [Algebra K L] [IsAlgClosed L]
    {ar : ι → Arrows n L} (ha : AlgebraicIndependent K (entries ar)) :
    pair l r d = true ↔ (∀ v, feasible l r d v) ∧ ∃ x, Represents l r d ar x := by
  have hg : ∀ v : ArmVertex ι n,
      (invert v).eval (X : Vars ι n → MvPolynomial (Vars ι n) K) Empty.elim ≠ 0 := by
    intro v
    rw [eval_invert]
    exact vertexMatrix_det_ne_zero K v
  rw [pair,Bool.and_eq_true,decide_eq_true_eq,onto_iff _ invert hg ha]
  apply and_congr_right
  intro _
  apply exists_congr
  intro x
  simp only [eval_motion,entries,eval_invert,Represents,Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]
  apply and_congr_left
  intro _
  exact ⟨fun h b => Matrix.ext fun i j => h ⟨b,i,j⟩,
    fun h t => congrFun₂ (h t.1) t.2.1 t.2.2⟩

end ThreePlane.Exchange.Algorithm.Joint
