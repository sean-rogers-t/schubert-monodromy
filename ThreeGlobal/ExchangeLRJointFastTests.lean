module

public import ThreeGlobal.ExchangeLRJointFastBands

/-!
# Numerical tests before the mixed Jacobian

At a pair, both restricted subobject problems have nonnegative excess.
At either canonical cut the relative excess is exactly zero by rigidity.
The acceptance proofs also establish the extremality needed for early exit.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Joint.Fast

open ThreePlane.Pair ThreePlane.Profile

variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {r c w : VectorZ ι n} {U : Packet ι n L}
    [Fintype ι] [CharZero K]

def meetEuler (r z : VectorZ ι n) : Prop :=
  euler z (dims ι n - (r + r - z)) = 0 ∧
  0 ≤ euler z (r - z) ∧ 0 ≤ euler (r - z) (dims ι n - (r + r - z))

instance (r z : VectorZ ι n) : Decidable (meetEuler r z) := by
  unfold meetEuler
  infer_instance

theorem meet_euler (q : Problem K ar r) (X Y : Fiber ar r) :
    meetEuler r (rk (X.val ⊓ Y.val)) := by
  have h := X.balanced q.zero
  have p := Y.balanced q.zero
  have e := pair_zero q.free h p
  have a := h.keep.inf p.keep
  have u := h.keep.sup p.keep
  have i := Triple.lower_bound q.free h a a a le_rfl le_rfl inf_le_left
  have j := Triple.upper_bound q.free h u u u le_rfl le_rfl le_sup_left
  rw [rk_sup,X.property.2,Y.property.2] at e j
  rw [X.property.2] at i
  rw [show r + r - rk (X.val ⊓ Y.val) - r = r - rk (X.val ⊓ Y.val) by abel] at j
  exact ⟨e,i,j⟩

theorem lower_euler (q : Problem K ar r) (X : Fiber ar r) (u : Lower ar X.val c U) :
    euler (rk U) (r - rk U) = 0 := by
  have a := Triple.lower_bound q.free (X.balanced q.zero) u.keep u.keep u.keep
    le_rfl le_rfl u.le
  have b := euler_nonpos_of_homZero (bot_preserved ar) u.keep u.keep X.property.1
    bot_le u.le u.rigid
  rw [rk_bot,sub_zero,X.property.2] at b
  rw [X.property.2] at a
  exact le_antisymm b a

theorem upper_euler (q : Problem K ar r) (X : Fiber ar r) (u : Upper ar X.val w U) :
    euler (rk U - r) (dims ι n - rk U) = 0 := by
  have a := Triple.upper_bound q.free (X.balanced q.zero) u.keep u.keep u.keep
    le_rfl le_rfl u.le
  have b := euler_nonpos_of_homZero X.property.1 u.keep u.keep (top_preserved ar)
    u.le le_top u.rigid
  rw [rk_top,X.property.2] at b
  rw [X.property.2] at a
  exact le_antisymm b a

variable [Encodable ι] [DecidableEq ι] [IsAlgClosed L]

def meetTest (r z : VectorZ ι n) : Bool :=
  decide (meetEuler r z) && distinct r z

def lowerTest (r c z : VectorZ ι n) : Bool :=
  decide (euler z c = 0 ∧ euler z (r-z) = 0) && nested z r

def upperTest (r w z : VectorZ ι n) : Bool :=
  decide (euler w (dims ι n-z) = 0 ∧ euler (z-r) (dims ι n-z) = 0) && nested r z

theorem meet_ok (q : Problem K ar r) (X Y : Fiber ar r) (ne : X ≠ Y) :
    meetTest r (rk (X.val ⊓ Y.val)) = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true (meet_euler q X Y),
    (distinct_iff q.free _ _).mpr ⟨X,Y,ne,rfl⟩⟩

theorem lower_ok (q : Problem K ar r) (X : Fiber ar r) (u : Lower ar X.val c U) :
    lowerTest r c (rk U) = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨u.zero,lower_euler q X u⟩,
    (nested_iff q.free _ _).mpr ⟨⟨U,u.keep,rfl⟩,X,u.le⟩⟩

theorem upper_ok (q : Problem K ar r) (X : Fiber ar r) (u : Upper ar X.val w U) :
    upperTest r w (rk U) = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨u.zero,upper_euler q X u⟩,
    (nested_iff q.free _ _).mpr ⟨X,⟨U,u.keep,rfl⟩,u.le⟩⟩

theorem lower_best (q : Problem K ar r) (X : Fiber ar r) (u : Lower ar X.val c U)
    (z : VectorZ ι n) (h : lowerTest r c z = true) : z ≤ rk U := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨A,Y,l⟩ := (nested_iff q.free _ _).mp b
  obtain ⟨g,hg⟩ := q.orbit Y X
  have k : move g A.val ≤ X.val := by
    rw [← hg,action_val]
    exact (move g).monotone l
  have le := u.greatest _ (keep_move g A.property.1) k (by
    rw [rk_move,A.property.2]
    exact (of_decide_eq_true a).1)
  simpa only [rk_move,A.property.2] using rk_mono le

theorem upper_best (q : Problem K ar r) (X : Fiber ar r) (u : Upper ar X.val w U)
    (z : VectorZ ι n) (h : upperTest r w z = true) : rk U ≤ z := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨Y,A,l⟩ := (nested_iff q.free _ _).mp b
  obtain ⟨g,hg⟩ := q.orbit Y X
  have k : X.val ≤ move g A.val := by
    rw [← hg,action_val]
    exact (move g).monotone l
  have le := u.least _ (keep_move g A.property.1) k (by
    rw [rk_move,A.property.2]
    exact (of_decide_eq_true a).1)
  simpa only [rk_move,A.property.2] using rk_mono le

end ThreePlane.Exchange.Algorithm.Joint.Fast
