module

public import ThreeGlobal.ExchangeGaugeColor

/-!
# The two windows in one ambient graph chart

The restriction arrows of two packets agree on the common part of
their graphs. The quotient arrows agree modulo the projected graph.
The two conclusions are simultaneous, with no condition on pivots of
the difference and no genericity requirement.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.PacketChart

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Frame Block

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} {r : VectorZ ι n} {ar : ι → Arrows n L}
    (g : PacketChart K r) {X Y : g.Graphs L}

theorem inc_on_common {v : ArmVertex ι n} {x : Fin (g.inside v) → L}
    (h : x ∈ g.insidePart X (g.packet Y) v) :
    g.inc Y v *ᵥ x = g.inc X v *ᵥ x := by
  change g.inc X v *ᵥ x ∈ g.packet Y v at h
  rw [← g.inc_range] at h
  obtain ⟨y,hy⟩ := h
  have hxy := congrArg (g.pull L v *ᵥ ·) hy
  rw [mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,g.pull_inc,g.pull_inc,one_mulVec,one_mulVec]
    at hxy
  exact hxy ▸ hy

theorem common_inside (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y)) :
    Obstruction.Window (g.insidePart X (g.packet Y)) ⊤
      (g.restriction Y ar - g.restriction X ar) := by
  refine ⟨?_,fun _ _ => Submodule.mem_top⟩
  intro e x h
  have w := congrArg (fun M => (g.pull L (armTarget e) * M) *ᵥ x)
    (g.restriction_commutes hx e)
  have z := congrArg (fun M => (g.pull L (armTarget e) * M) *ᵥ x)
    (g.restriction_commutes hy e)
  simp only [← Matrix.mul_assoc,g.pull_inc,Matrix.one_mul,← mulVec_mulVec,g.inc_on_common h] at w z
  rw [Pi.sub_apply,sub_mulVec,sub_eq_zero]
  exact z.symm.trans w

theorem push_arrow (hx : preserved ar (g.packet X)) (e : ArmArrow ι n) :
    matrixOf ar e * g.push L (armSource e) =
      g.inc X (armTarget e) * g.extensionBlock X ar e +
      g.push L (armTarget e) * g.quotient X ar e := by
  have h := congrArg (fun A => A * matrixOf ar e * g.push L (armSource e))
    (g.total X (armTarget e))
  rw [Matrix.add_mul,Matrix.add_mul,Matrix.one_mul,
    Matrix.mul_assoc (g.inc X _) (g.pull L _) _,Matrix.mul_assoc (g.inc X _),
    g.extension_as_matrix X,Matrix.mul_assoc (g.push L _) (g.proj X _) _,g.quotient_commutes hx,
    Matrix.mul_assoc (g.push L _),Matrix.mul_assoc (g.quotient X _ _),
    g.proj_push,Matrix.mul_one] at h
  exact h.symm

theorem common_outside (hx : preserved ar (g.packet X)) (hy : preserved ar (g.packet Y)) :
    Obstruction.Window ⊥ (g.outsidePart X (g.packet Y))
      (g.quotient Y ar - g.quotient X ar) := by
  constructor
  · intro e x h
    rw [show x = 0 from h,mulVec_zero]
  intro e x
  have h := congrArg (fun A => g.proj X (armTarget e) * A) (g.push_arrow hy e)
  rw [← Matrix.mul_assoc,g.quotient_commutes hx,Matrix.mul_assoc,g.proj_push,Matrix.mul_one,
    Matrix.mul_add,← Matrix.mul_assoc (g.proj X _) (g.push L _),g.proj_push,Matrix.one_mul] at h
  rw [Pi.sub_apply,h,sub_add_cancel_right,Matrix.neg_mulVec,← mulVec_mulVec]
  refine ⟨_,?_,show g.proj X (armTarget e) *ᵥ
    -((g.inc Y (armTarget e) * g.extensionBlock Y ar e) *ᵥ x) = _ from mulVec_neg _ _⟩
  apply Submodule.neg_mem
  rw [← g.inc_range,← mulVec_mulVec]
  exact ⟨_,rfl⟩

end ThreePlane.Exchange.PacketChart
