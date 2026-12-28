module

public import ThreeGlobal.ExchangeLRJointFastOrder
public import ThreeGlobal.ExchangeLRJointFastSlope

/-!
# Necessary intervals for each arm entry

Containment and ambient dimensions give a static interval. The already
chosen target restricts this by monotonicity and a bound on the permitted
jump. The formulas also cover skipped steps and the terminal arrow.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Joint.Fast

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Compute.LR.Saturate

variable {ι L K : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {ar : ι → Arrows n L} {r c w : VectorZ ι n}

def band (lo hi rise target : ℤ) : Band :=
  if 0 ≤ target then (max lo (target - rise), min hi target) else (lo,hi)

private theorem band_ok {lo hi rise target x y : ℤ} (l : lo ≤ x) (h : x ≤ hi)
    (inc : x ≤ y) (jump : y - x ≤ rise) (matchY : 0 ≤ target → target = y) :
    (band lo hi rise target).1 ≤ x ∧ x ≤ (band lo hi rise target).2 := by
  unfold band
  split
  next e =>
    rw [matchY e]
    exact ⟨max_le l (by omega),le_min h inc⟩
  exact ⟨l,h⟩

def meetMin (r : VectorZ ι n) (v : ArmVertex ι n) : ℤ :=
  max 0 (r v + r v - dims ι n v)

def meetLimits (r : VectorZ ι n) : Limits ι n := fun b p =>
  let s := armSource b
  let t := armTarget b
  band (meetMin r s) (r s) (r t - r s) (p t)

def lowerLimits (r c : VectorZ ι n) : Limits ι n := fun b p =>
  let s := armSource b
  let t := armTarget b
  let growCap := if c s ≤ c t then r t - r s else dims ι n t
  let cap := if t ≠ none ∧ c (above t) < c t then 0 else growCap
  band 0 (r s) cap (p t)

def upperLimits (r w : VectorZ ι n) : Limits ι n := fun b p =>
  let s := armSource b
  let t := armTarget b
  let growCap := if prior w s < w s then dims ι n t - dims ι n s else dims ι n t
  let cap := if t ≠ none ∧ w t ≤ w s then min (r t - r s) growCap else growCap
  band (r s) (dims ι n s) cap (p t)

private theorem ceiling (U : Packet ι n L) : rk U ≤ dims ι n :=
  (rk_mono (show U ≤ ⊤ from le_top)).trans_eq rk_top

private theorem trivial_jump (U : Packet ι n L) (b : ArmArrow ι n) :
    rk U (armTarget b) - rk U (armSource b) ≤ dims ι n (armTarget b) :=
  (sub_le_self _ (rk_nonneg _ _)).trans (ceiling U _)

theorem meet_floor (X Y : Fiber ar r) (v : ArmVertex ι n) :
    meetMin r v ≤ rk (X.val ⊓ Y.val) v := by
  have h := ceiling (X.val ⊔ Y.val) v
  rw [rk_sup,X.property.2,Y.property.2,Pi.sub_apply,Pi.add_apply] at h
  exact max_le (rk_nonneg _ _) (sub_le_comm.mp h)

theorem meet_ceiling (X Y : Fiber ar r) : rk (X.val ⊓ Y.val) ≤ r :=
  (rk_mono (show X.val ⊓ Y.val ≤ X.val from inf_le_left)).trans_eq X.property.2

variable [Fintype ι] [CharZero K] {U : Packet ι n L}

theorem meet_available (q : Problem K ar r) (X Y : Fiber ar r)
    (b : ArmArrow ι n) (p : VectorZ ι n) (hp : Agrees p (rk (X.val ⊓ Y.val))) :
    (meetLimits r b p).1 ≤ rk (X.val ⊓ Y.val) (armSource b) ∧
      rk (X.val ⊓ Y.val) (armSource b) ≤ (meetLimits r b p).2 := by
  apply band_ok (meet_floor X Y _) (meet_ceiling X Y _)
    (increasing q.free (X.property.1.inf Y.property.1) b) _ (hp _)
  have e := step_shift q X Y b
  simp only [shift,X.property.2,Pi.sub_apply] at e
  omega

omit [CharZero K] in
theorem lower_available (q : Problem K ar r) (X : Fiber ar r) (l : Lower ar X.val c U)
    (b : ArmArrow ι n) (p : VectorZ ι n) (hp : Agrees p (rk U)) :
    (lowerLimits r c b p).1 ≤ rk U (armSource b) ∧
      rk U (armSource b) ≤ (lowerLimits r c b p).2 := by
  have hi : rk U ≤ r := (rk_mono l.le).trans_eq X.property.2
  apply band_ok (rk_nonneg U _) (hi _) (increasing q.free l.keep b) _ (hp _)
  split
  next h => exact sub_nonpos.mpr (lower_shrink l b h.1 h.2)
  split
  next h =>
    have e := lower_grow X.property.1 l b h
    rw [X.property.2] at e
    omega
  exact trivial_jump U b

omit [CharZero K] in
theorem upper_available (q : Problem K ar r) (X : Fiber ar r) (l : Upper ar X.val w U)
    (b : ArmArrow ι n) (p : VectorZ ι n) (hp : Agrees p (rk U)) :
    (upperLimits r w b p).1 ≤ rk U (armSource b) ∧
      rk U (armSource b) ≤ (upperLimits r w b p).2 := by
  have lo : r ≤ rk U := X.property.2.symm.le.trans (rk_mono l.le)
  apply band_ok (lo _) (ceiling U _) (increasing q.free l.keep b) _ (hp _)
  have g : rk U (armTarget b) - rk U (armSource b) ≤
      if prior w (armSource b) < w (armSource b) then
        dims ι n (armTarget b) - dims ι n (armSource b) else dims ι n (armTarget b) := by
    split
    next h =>
      have e := upper_grow l b h
      omega
    exact trivial_jump U b
  split
  next h =>
    have e := upper_shrink X.property.1 l b h.1 h.2
    rw [X.property.2] at e
    exact le_min (by omega) g
  exact g

end ThreePlane.Exchange.Algorithm.Joint.Fast
