module

public import ThreeGlobal.ExchangeThreeMotion
public import ThreeGlobal.ExchangeThreeBetween

/-!
# The mixed Euler terms of a triple with two equal displacements

The triple excess is nonnegative by simultaneous motion. Two ordinary
mixed inequalities and the equality of the two pair ranks remove its
positive terms. Each remaining term is the negative of a nonnegative
Euler pairing, so all three vanish.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Triple

open Matrix Module ThreePlane.Pair ThreePlane.Profile

variable {L ι : Type} [Field L] {n : ℕ} [Fintype ι]
variable {A B C : Packet ι n L}

theorem formula (A B C : Packet ι n L) :
    excess (combined A B C) =
      excess (joint A B) + euler (rk C) (dims ι n - rk C) -
      euler (rk (A ⊓ C)) (dims ι n - rk (A ⊔ C)) -
      euler (rk (B ⊓ C)) (dims ι n - rk (B ⊔ C)) +
      euler (rk ((A ⊓ B) ⊓ C)) (dims ι n - rk (A ⊔ B)) +
      euler (rk (A ⊓ B)) (dims ι n - rk ((A ⊔ B) ⊔ C)) -
      euler (rk ((A ⊓ B) ⊓ C)) (dims ι n - rk ((A ⊔ B) ⊔ C)) -
      euler (rk ((A ⊓ B) ⊓ C)) (rk C - rk ((A ⊓ C) ⊔ (B ⊓ C))) -
      euler (rk ((A ⊔ C) ⊓ (B ⊔ C)) - rk C) (dims ι n - rk ((A ⊔ B) ⊔ C)) := by
  have lo := rk_sup (A ⊓ C) (B ⊓ C)
  rw [inf_inf_inf_comm,inf_idem] at lo
  have up := rk_inf (A ⊔ C) (B ⊔ C)
  rw [sup_sup_sup_comm,sup_idem] at up
  rw [combined_excess,lo,up,rk_inf (A ⊔ B) C,rk_sup (A ⊓ B) C,
    rk_sup A B,rk_sup A C,rk_sup B C]
  simp only [add_left,sub_left,add_right,sub_right]
  abel

variable {K : Type} [Field K] [Algebra K L] [CharZero K] {ar : ι → Arrows n L}

/-- At two equal pair ranks, intersecting the sources and summing the
targets still gives zero against the original opposite block. -/
theorem two_zeros (hi : AlgebraicIndependent K (entries ar))
    (h : Balanced ar A) (p : Balanced ar B) (r : Balanced ar C)
    (a : rk (A ⊓ C) = rk (A ⊓ B)) (b : rk (A ⊔ C) = rk (A ⊔ B)) :
    euler (rk ((A ⊓ B) ⊓ C)) (dims ι n - rk (A ⊔ B)) = 0 ∧
    euler (rk (A ⊓ B)) (dims ι n - rk ((A ⊔ B) ⊔ C)) = 0 := by
  have e := pair_zero hi h p
  have i := h.keep.inf p.keep
  have j := h.keep.sup p.keep
  constructor
  · have bound := mixed hi h.keep (i.sup (h.keep.inf r.keep)) j
      (sup_le inf_le_left inf_le_left) le_sup_left
    rw [rk_sup,inf_inf_inf_comm,inf_idem,← inf_assoc,a,sub_left,add_left,e] at bound
    have := mixed hi h.keep (i.inf r.keep) j (inf_le_left.trans inf_le_left) le_sup_left
    omega
  have bound := mixed hi h.keep i (j.inf (h.keep.sup r.keep)) inf_le_left
    (le_inf le_sup_left le_sup_left)
  have mod' := rk_mod_right (A ⊔ B) (A ⊔ C) (rk (A ⊓ B))
  rw [sup_sup_sup_comm,sup_idem,← sup_assoc,b,e] at mod'
  have := mixed hi h.keep i (j.sup r.keep) inf_le_left (le_sup_left.trans le_sup_left)
  omega

theorem lower_zero (hi : AlgebraicIndependent K (entries ar))
    (h : Balanced ar A) (p : Balanced ar B) (r : Balanced ar C)
    (a : rk (A ⊓ C) = rk (A ⊓ B)) (b : rk (A ⊔ C) = rk (A ⊔ B)) :
    euler (rk ((A ⊓ B) ⊓ C)) (rk C - rk ((A ⊓ C) ⊔ (B ⊓ C))) = 0 := by
  have free := excess_bound hi h.keep p.keep r.keep
  obtain ⟨i,j⟩ := two_zeros hi h p r a b
  rw [formula,joint_excess,h.zero,p.zero,r.zero,pair_zero hi h p,pair_zero hi h r,
    pair_zero hi p r,i,j] at free
  have bound := mixed hi h.keep ((h.keep.inf p.keep).inf r.keep) ((h.keep.sup p.keep).sup r.keep)
    (inf_le_left.trans inf_le_left) (le_sup_left.trans le_sup_left)
  have lo := lower_bound hi r (h.keep.inf r.keep) ((h.keep.inf p.keep).inf r.keep)
    ((h.keep.inf r.keep).sup (p.keep.inf r.keep)) (inf_le_inf inf_le_left le_rfl)
    le_sup_left (sup_le inf_le_right inf_le_right)
  have up := upper_bound hi r (h.keep.sup r.keep) ((h.keep.sup r.keep).inf (p.keep.sup r.keep))
    ((h.keep.sup p.keep).sup r.keep) inf_le_left (sup_le_sup le_sup_left le_rfl)
    (le_inf le_sup_right le_sup_right)
  omega

end ThreePlane.Exchange.Triple
