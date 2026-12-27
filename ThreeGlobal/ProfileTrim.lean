module

public import ThreeGlobal.ProfileFew

/-!
# Discarding arms in the mixed Euler inequality

The source subrepresentation may be set to zero along any collection
of inward arms. In particular the mixed nonnegativity test applies even
after forgetting those flags. For the diagonal estimate the discarded
terms need to have nonnegative sign.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Profile

open Matrix Module ThreePlane.Pair ThreePlane.Frame

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]
    {n k : ℕ} {h : ι → Fin (n+1) → ℕ}

def keep (D : Finset ι) : ArmVertex ι n → Prop
  | none => True
  | some (i,_) => i ∈ D

theorem keep_step (D : Finset ι) (b : ArmArrow ι n) :
    keep D (armSource b) → keep D (armTarget b) := by
  rcases b with ⟨i,_|j⟩
  · exact fun _ => trivial
  exact id

open Classical in
def trimVector (D : Finset ι) (x : VectorZ ι n) : VectorZ ι n :=
  fun v => if keep D v then x v else 0

open Classical in
def trimPacket (D : Finset ι) (x : Packet ι n L) : Packet ι n L :=
  fun v => if keep D v then x v else ⊥

theorem trim_le (D : Finset ι) (x : Packet ι n L) : trimPacket D x ≤ x := by
  intro v
  unfold trimPacket
  split
  · exact le_rfl
  exact bot_le

theorem preserved.trim {ar : ι → Arrows n L} {U : Packet ι n L}
    (hu : preserved ar U) (D : Finset ι) : preserved ar (trimPacket D U) := by
  intro b x hx
  by_cases he : keep D (armSource b)
  · rw [trimPacket, ite_eq_left (keep_step D b he)]
    rw [trimPacket, ite_eq_left he] at hx
    exact hu b x hx
  rw [trimPacket, ite_eq_right he] at hx
  rw [Submodule.mem_bot] at hx
  rw [hx, mulVec_zero]
  exact zero_mem _

variable [Fintype ι]

theorem mixed_trim [CharZero K] (D : Finset ι) (z w : ChainPair h k L)
    (hi : AlgebraicIndependent K (entries z.ar))
    (har : z.ar = w.ar) (hl : ∀ v, z.leftAt v = w.leftAt v) :
    0 ≤ euler (trimVector D (asInt (code z))) (exterior h k (asInt (code w))) := by
  let U : Packet ι n L := z.leftAt ⊓ z.rightAt
  let C : System ι n L := fun u v => stable (trimPacket D U u) (w.leftAt v ⊔ w.rightAt v)
  have he (u v : ArmVertex ι n) : coRank C u v =
      trimVector D (asInt (code z)) u * exterior h k (asInt (code w)) v := by
    unfold coRank C
    rw [stable_rank,codim_sum,sub_sub_cancel,trimPacket,trimVector]
    by_cases hk : keep D u
    · rw [ite_eq_left hk,ite_eq_left hk]
      rfl
    rw [ite_eq_right hk,ite_eq_right hk]
    simp
  have hb : 0 ≤ excess C := by
    apply excess_nonneg C z.ar
    · have hw := (left_preserved w).sup (right_preserved w)
      rw [← har] at hw
      exact preserves_change (((left_preserved z).inf (right_preserved z)).trim D) hw
    intro N
    obtain ⟨X,hX⟩ := velocity z hi N
    refine ⟨X,fun b x hx => Submodule.mem_sup_left ?_⟩
    rw [← hl]
    exact (hX b).1 x ((trim_le D U _) hx).1
  simpa only [excess,he,euler] using hb

def cost (x y : VectorZ ι n) (i : ι) : ℤ :=
  armForm (fun t => x (some (i,t))) (fun t => y (some (i,t))) (y none)

theorem euler_trim (D : Finset ι) (x y : VectorZ ι n) :
    euler (trimVector D x) y = x none * y none + ∑ i ∈ D, cost x y i := by
  classical
  rw [euler_arms]
  have ht : trimVector D x none = x none := ite_eq_left (show keep D (none : ArmVertex ι n) from trivial)
  rw [ht]
  congr 1
  have hc : ∑ i : ι, cost (trimVector D x) y i =
      ∑ i ∈ D, cost (trimVector D x) y i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hz (t : Fin (n+1)) : trimVector D x (some (i,t)) = 0 :=
      ite_eq_right (show ¬keep D (some (i,t)) from hi)
    simp [cost,hz,armForm]
  refine hc.trans (Finset.sum_congr rfl ?_)
  intro i hi
  have he (t : Fin (n+1)) : trimVector D x (some (i,t)) = x (some (i,t)) :=
    ite_eq_left (show keep D (some (i,t)) from hi)
  simp only [cost, he]

theorem diagonal_trim (D : Finset ι) (x y : VectorZ ι n)
    (hz : euler x y ≤ 0) (hc : ∀ i ∉ D, 0 ≤ cost x y i) :
    euler (trimVector D x) y ≤ 0 := by
  rw [euler_trim]
  apply le_trans _ hz
  rw [euler_arms]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ D) (fun i _ h => hc i h))

theorem trimmed_square (D : Finset ι) (z w : VectorZ ι n) (h : ι → Fin (n+1) → ℕ) (k : ℕ)
    (hz : euler (trimVector D z) (exterior h k z) ≤ 0)
    (hw : euler (trimVector D w) (exterior h k w) ≤ 0)
    (hzw : 0 ≤ euler (trimVector D z) (exterior h k w))
    (hwz : 0 ≤ euler (trimVector D w) (exterior h k z)) :
    euler (trimVector D (z - w)) (z - w) ≤ 0 := by
  have e : euler (trimVector D (z-w)) (z-w) =
      euler (trimVector D z) (exterior h k z) + euler (trimVector D w) (exterior h k w) -
      euler (trimVector D z) (exterior h k w) - euler (trimVector D w) (exterior h k z) := by
    simp only [euler_trim, cost, armForm, exterior, Pi.sub_apply, Pi.add_apply, sub_mul, mul_sub,
      mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  omega

theorem trimmed_estimate (D : Finset ι) (x : VectorZ ι n)
    (h : euler (trimVector D x) x ≤ 0) :
    2 * x none ^ 2 ≤ (D.card : ℤ) * (x none ^ 2 - x none) := by
  rw [euler_trim, ← pow_two] at h
  have hp := Finset.sum_le_sum (s := D)
    (fun i _ => arm_cost (fun t => x (some (i,t))) (x none))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hp
  simp only [Finset.sum_const,nsmul_eq_mul] at hp
  unfold cost at h
  linarith only [hp,h]

end ThreePlane.Profile
