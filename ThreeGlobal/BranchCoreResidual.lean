module

public import ThreeGlobal.BranchCoreFixed

import Schubert.PenSimpleGeneric

/-!
# The residual differential is surjective at a critical packet

One can work over the residue field itself. No global choice of a
normal covector or Gauss image parameterization is required.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Cover

namespace Branch

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
  {ar : ι → Arrows n L} {H P U R T : Packet ι n L} {a c r : VectorZ ι n}

variable {I S : Packet ι n L} {W : Submodule L (Motions ι n L)}


variable [Fintype ι] [CharZero K]

/-- Interchanging two differentiations costs a tangent vector.
Consequently residual velocities leave the critical hyperplane fixed. -/
theorem Core.fixed (c : Core ar W I S) (ht : (entryIdeal K (entries ar)).height = 1)
    (h : preserved ar H) (e : attained ar H = W) (crit : W ≠ ⊤)
    (D : Derivation K L L)
    (zero : ∀ b x, x ∈ I (armSource b) → speed D ar b *ᵥ x = 0)
    (land : ∀ b x, speed D ar b *ᵥ x ∈ S (armTarget b)) :
    ∀ M ∈ W, rate D M ∈ W := by
  intro M hm
  obtain ⟨E,rfl⟩ := speed_of_mem ht h (e.symm ▸ crit) (e.symm ▸ hm)
  have se : rate E (speed D ar) ∈ W := by
    apply c.inside
    intro b x hx
    have eq := derivative_mulVec E (speed D ar b) x
    rw [zero b _ hx,show E ∘ (0 : Fin _ → L) = 0 from funext (fun _ => map_zero E)] at eq
    rw [rate,eq_neg_of_add_eq_zero_right eq.symm]
    exact (S (armTarget b)).neg_mem (land b (E ∘ x))
  obtain ⟨Z,hZ⟩ := speed_bracket D E ar
  have z : speed Z ar ∈ W := e ▸ derived_attained Z h
  rw [hZ] at z
  simpa using W.add_mem z se

theorem Core.residual (c : Core ar W I S) (ht : (entryIdeal K (entries ar)).height = 1)
    (h : preserved ar H) (e : attained ar H = W) (crit : W ≠ ⊤) :
    Solves ar I H H S := by
  obtain ⟨lo,hi⟩ := c.bounds h e
  intro N ni ns
  choose F subF fixF using fun v => matrix_projection (S v)
  choose E subE fixE using fun v => matrix_projection (I v)
  let M : Motions ι n L := fun b => F (armTarget b) * N b * (1 - E (armSource b))
  have zero (b) x (hx : x ∈ I (armSource b)) : M b *ᵥ x = 0 := by
    unfold M
    rw [← mulVec_mulVec,sub_mulVec,one_mulVec,fixE _ _ hx,sub_self,mulVec_zero]
  have land (b) x : M b *ᵥ x ∈ S (armTarget b) := by
    unfold M
    rw [← mulVec_mulVec,← mulVec_mulVec]
    exact subF _ _
  have hm : M ∈ W := c.inside M (fun b x _ => land b x)
  obtain ⟨D,hD⟩ := speed_of_mem ht h (e.symm ▸ crit) (e.symm ▸ hm)
  rw [hD] at zero land
  have fx := c.fixed ht h e crit D zero land
  have il := c.low_fixed fx zero
  have sh := c.high_fixed fx land
  choose X xs xh xi using fun v => triple_velocity D (S v) (H v) (I v) ((lo.trans hi) v)
  refine ⟨X,fun v x hx => ?_,fun v x hx => ?_,fun b => ?_⟩
  · apply lo v
    simpa only [sub_sub_cancel] using (I v).sub_mem (il _ _ hx) (xi v x hx)
  · simpa only [sub_sub_cancel] using (S v).sub_mem (sh _ _ (hi v hx)) (xs v x (hi v hx))
  have corr : N b - M b ∈ stable (H (armSource b)) (H (armTarget b)) := by
    intro x hx
    unfold M
    rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,
      mulVec_sub,mulVec_sub,fixF _ _ (ns b x hx),
      fixF _ _ (hi _ (ni b _ (subE _ _))),sub_sub_cancel]
    exact ni b _ (subE _ _)
  have att : M b - deltaAt ar X b ∈ stable (H (armSource b)) (H (armTarget b)) := by
    rw [hD]
    exact arrow_velocity (xh _) (xh _) (h b)
  simpa only [sub_add_sub_cancel] using (stable _ _).add_mem corr att

end Branch

end ThreePlane.Exchange
