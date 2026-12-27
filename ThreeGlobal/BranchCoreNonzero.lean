module

public import ThreeGlobal.BranchCoreTangent

import Schubert.PenSimpleGeneric

/-!
# The common nonzero derivative of a simple fold

A nonzero second-order obstruction forces a nonzero map from the
lower endpoint of the conormal interval to the exterior of the upper
endpoint. The two endpoints work simultaneously at all critical points.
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

theorem Core.nonzero (c : Core ar W I S) (ht : (entryIdeal K (entries ar)).height = 1)
    (h : Balanced ar H) (e : attained ar H = W)
    {X : Changes ι n L}
    (tx : ∀ b, deltaAt ar X b ∈ stable (H (armSource b)) (H (armTarget b)))
    (obs : (fun b => X (armTarget b) * deltaAt ar X b) ∉ attained ar H) :
    ¬ ∀ v, X v ∈ stable (I v) (S v) := by
  intro res
  obtain ⟨lo,hi⟩ := c.bounds h.keep e
  have crit : W ≠ ⊤ := fun eq => obs (by rw [e,eq]; exact Submodule.mem_top)
  have nz : X ∉ linearSystem H S := by
    intro xs
    apply obs
    rw [e]
    apply c.inside
    intro b x hx
    rw [← mulVec_mulVec]
    exact xs _ (Set.mem_univ _) _ (tx _ x (lo _ hx))
  choose F land fixF using fun v => matrix_projection (S v)
  let A : Changes ι n L := fun v => F v * X v
  have sub (v) x : A v *ᵥ x ∈ S v := by
    unfold A
    rw [← mulVec_mulVec]
    exact land v _
  have same (v) x (hx : x ∈ I v) : A v *ᵥ x = X v *ᵥ x := by
    unfold A
    rw [← mulVec_mulVec,fixF _ _ (res v x hx)]
  have ai (b) : deltaAt ar A b ∈ stable (I (armSource b)) (H (armTarget b)) := by
    intro x hx
    rw [deltaAt,sub_mulVec,← mulVec_mulVec,same _ _ (c.left b _ hx),← mulVec_mulVec,same _ _ hx,mulVec_mulVec,mulVec_mulVec,← sub_mulVec]
    exact tx b x (lo _ hx)
  have as' (b) : deltaAt ar A b ∈ stable (H (armSource b)) (S (armTarget b)) :=
    preserves_change h.keep c.right A (fun v x _ => sub v x) b
  obtain ⟨Z,zi,zs,eq⟩ := c.residual ht h.keep e crit (delta ar A) ai as'
  have tangent : A - Z ∈ tangents ar H := by
    intro b _
    change delta ar (A-Z) b ∈ _
    rw [map_sub,Pi.sub_apply]
    exact eq b
  have lands : A - Z ∈ linearSystem H S := by
    intro v _ x hx
    rw [Pi.sub_apply,sub_mulVec]
    exact (S _).sub_mem (sub v x) (zs v x hx)
  have null := tangent_forced ht h hi (fun b _ => tx b) nz _ tangent lands
  have low (v) x (hx : x ∈ I v) : X v *ᵥ x ∈ H v := by
    have hz := null v (Set.mem_univ _) x (lo _ hx)
    rw [Pi.sub_apply,sub_mulVec,same _ _ hx] at hz
    simpa using (H _).add_mem hz (zi _ x hx)
  apply obs
  let U : Changes ι n L := fun v => X v * X v
  have hu : delta ar U ∈ attained ar H := (mem_attained _).mpr
    ⟨U,fun b => by change delta ar U b - delta ar U b ∈ _; simp⟩
  apply (Submodule.sub_mem_iff_left _ hu).mp
  rw [e]
  apply c.inside
  intro b
  change X (armTarget b) * deltaAt ar X b - deltaAt ar U b ∈ _
  unfold U
  have id : (X (armTarget b) * deltaAt ar X b) -
      deltaAt ar (fun v => X v * X v) b = -(deltaAt ar X b * X (armSource b)) := by
    simp only [deltaAt,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  rw [id]
  apply Submodule.neg_mem
  -- The last remainder is annihilated by the common normal.
  intro x hx
  rw [← mulVec_mulVec]
  exact hi _ (tx b _ (low _ x hx))

end Branch

end ThreePlane.Exchange
