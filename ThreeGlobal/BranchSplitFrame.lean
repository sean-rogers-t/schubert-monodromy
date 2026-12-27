module

public import ThreeGlobal.BranchLabelFamily
public import ThreeGlobal.ExchangeLocalCuts

/-!
# Splitting along a marked packet

The restriction and quotient use the same two graph bases as the
existing parameter chart. Their off-diagonal block records the
extension of these two arrow families.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix Module ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Affine
open Obstruction Block

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {t r : VectorZ ι n} {d : ArmVertex ι n → ℕ} {ar : ι → Arrows n L}
    {P : Packet ι n L}

namespace Block.Chart

variable (a : Chart K d r) (x : a.Slot → L)

theorem incl_range (v : ArmVertex ι n) :
    (a.incl x v).mulVecLin.range = (a.gauge v).plane (a.gr x v) := range_reindex _ _

theorem project_kernel (v : ArmVertex ι n) :
    (a.project x v).mulVecLin.ker = (a.gauge v).plane (a.gr x v) := by
  rw [← a.incl_range]
  ext z
  constructor
  · intro hz
    rw [LinearMap.mem_ker,mulVecLin_apply] at hz
    refine ⟨a.retract v *ᵥ z,?_⟩
    rw [mulVecLin_apply]
    simpa only [sequence,hz,Matrix.mulVec_zero,add_zero] using (a.sequence x).complementary v z
  rintro ⟨u,rfl⟩
  rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,
    a.project_incl,Matrix.zero_mulVec]

end Block.Chart

namespace PacketChart

variable (g : PacketChart K t) {X : g.Graphs L}

abbrev insidePart (X : g.Graphs L) (P : Packet ι n L) := g.below X P

abbrev outsidePart (X : g.Graphs L) (P : Packet ι n L) := g.above X P

theorem insidePart_keeps (hx : preserved ar (g.packet X)) (hp : preserved ar P) :
    keeps (g.restriction X ar) (g.insidePart X P) := g.below_keeps hx hp

theorem outsidePart_keeps (hx : preserved ar (g.packet X)) (hp : preserved ar P) :
    keeps (g.quotient X ar) (g.outsidePart X P) := g.above_keeps hx hp

theorem insidePart_ranks (X : g.Graphs L) (P : Packet ι n L) :
    ranks (g.insidePart X P) = rk (P ⊓ g.packet X) := by
  funext v
  have h := (Submodule.equivMapOfInjective _ (g.inc_injective X v) (g.below X P v)).finrank_eq
  rw [below,Submodule.map_comap_eq,g.inc_range,inf_comm] at h
  exact congrArg Nat.cast h

theorem outsidePart_ranks (X : g.Graphs L) (P : Packet ι n L) :
    ranks (g.outsidePart X P) = rk P - rk (P ⊓ g.packet X) := by
  funext v
  have h := dim_image (g.proj X v).mulVecLin (P v) ⊥
  rw [bot_sup_eq, finrank_bot, Nat.cast_zero, sub_zero, ← LinearMap.ker,g.proj_kernel] at h
  exact h.symm

def asBlock : Chart K (fun v : ArmVertex ι n => armDim v) t := ⟨g.gauge⟩

def pull (L : Type) [Field L] [Algebra K L] :
    VertexMaps (fun v => armDim v) g.inside L :=
  g.asBlock.retract (L := L)

def push (L : Type) [Field L] [Algebra K L] :
    VertexMaps g.outside (fun v => armDim v) L :=
  g.asBlock.push (L := L)

def extensionBlock (X : g.Graphs L) (ar : ι → Arrows n L) :
    ArrowMaps g.outside g.inside L := fun e =>
  (g.blocks X ar e).B.submatrix (g.inIndex (armTarget e)) (g.outIndex (armSource e))

theorem pull_inc (X : g.Graphs L) (v) : g.pull L v * g.inc X v = 1 :=
  g.asBlock.retract_incl (g.parameters X (unpack (fun _ => 0))) v

theorem proj_push (X : g.Graphs L) (v) : g.proj X v * g.push L v = 1 :=
  g.asBlock.project_push (g.parameters X (unpack (fun _ => 0))) v

theorem proj_inc (X : g.Graphs L) (v) : g.proj X v * g.inc X v = 0 :=
  g.asBlock.project_incl (g.parameters X (unpack (fun _ => 0))) v

theorem total (X : g.Graphs L) (v) :
    g.inc X v * g.pull L v + g.push L v * g.proj X v = 1 :=
  g.asBlock.incl_project (g.parameters X (unpack (fun _ => 0))) v

theorem pull_push (v) : g.pull L v * g.push L v = 0 := by
  let X : g.Graphs L := fun _ => 0
  have h := congrArg (fun A => g.pull L v * A * g.push L v) (g.total X v)
  rw [Matrix.mul_add,← Matrix.mul_assoc, g.pull_inc, Matrix.one_mul,
    Matrix.add_mul, Matrix.mul_assoc (g.pull L v) (g.push L v * _),
    Matrix.mul_assoc (g.push L v), g.proj_push, Matrix.mul_one, Matrix.mul_one] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

theorem extension_as_matrix (X : g.Graphs L) (ar : ι → Arrows n L) (e : ArmArrow ι n) :
    g.pull L (armTarget e) * matrixOf ar e * g.push L (armSource e) =
      g.extensionBlock X ar e := by
  let S := armSource e
  let T := armTarget e
  let R := fromCols (1 : Matrix (g.Dom T) (g.Dom T) L) (0 : Matrix (g.Dom T) (g.Cod T) L)
  let J := fromRows (0 : Matrix (g.Dom S) (g.Cod S) L) (1 : Matrix (g.Cod S) (g.Cod S) L)
  let M := (g.gauge S).arrow (g.gauge T) (matrixOf ar e)
  have h : R * M * J = M.toBlocks₁₂ := by
    rw [← fromBlocks_toBlocks M]
    simp [R,J,fromCols_mul_fromBlocks,fromCols_mul_fromRows]
  change ((R * (g.gauge T).toChart L).submatrix (g.inIndex T) id *
    (matrixOf ar e).submatrix id id) *
    (((g.gauge S).ofChart L * J).submatrix id (g.outIndex S)) =
    M.toBlocks₁₂.submatrix (g.inIndex T) (g.outIndex S)
  rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, ← h]
  simp only [M,Gauge.arrow,Matrix.mul_assoc]

theorem pull_arrow (hx : preserved ar (g.packet X)) (e : ArmArrow ι n) :
    g.pull L (armTarget e) * matrixOf ar e =
      g.restriction X ar e * g.pull L (armSource e) +
      g.extensionBlock X ar e * g.proj X (armSource e) := by
  have h := congrArg (fun A => g.pull L (armTarget e) * matrixOf ar e * A)
    (g.total X (armSource e))
  rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_assoc _ (matrixOf ar e),
    g.restriction_commutes hx, ← Matrix.mul_assoc, g.pull_inc, Matrix.one_mul,
    ← Matrix.mul_assoc _ (g.push L _), g.extension_as_matrix X, Matrix.mul_one] at h
  exact h.symm

end PacketChart

end ThreePlane.Exchange
