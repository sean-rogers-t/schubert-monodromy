module

public import ThreeGlobal.ExchangeLRFastHeight
public import ThreeGlobal.ExchangeLRDPBoundStores

public import Mathlib.Data.Nat.Choose.Bounds

/-! A single polynomial bound, at fixed input height, for every center and every stage. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open DP

def amount (n d h : ℕ) := d * ((2*n+2)^(h+1)) * ((d*n^2+1) * ((2*n+2)^h)^2)

theorem choose_small {a b h c : ℕ} (ha : a ≤ c) (hb : b ≤ h) (hc : 0 < c) :
    a.choose b ≤ c^h :=
  (Nat.choose_le_pow a b).trans
    ((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right hc hb))

theorem amount_le {a b c u w h d : ℕ} (ha : a ≤ 2*n+2) (hb : b ≤ h+1)
    (hc : c ≤ 2*n+2) (hu : u ≤ h) (hw : w ≤ n^2) :
    (d*a.choose b)*((d*w + 1)*(c.choose u)^2) ≤ amount n d h := by
  unfold amount
  exact Nat.mul_le_mul (Nat.mul_le_mul_left d (choose_small ha hb (by omega)))
    (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left _ hw) le_rfl)
    (Nat.pow_le_pow_left (choose_small hc hu (by omega)) 2))

variable [Fintype ι] [DecidableEq ι] {h : ℕ} {z : ℤ}

theorem meet_le (o : Ordinary r) (b : (r none).toNat ≤ h)
    (hz : z ∈ trials r) (l : List ι) :
    candidates ((meetings r).offered z) l ≤ amount n l.length h := by
  have := o.central_range
  have hz' := trial_center hz
  apply (o.meet_candidates hz l).trans
  apply amount_le <;> omega

theorem down_le (o : Ordinary r) (b : (r none).toNat ≤ h)
    (q : Problem K ar r) (A B : Fiber ar r) (hz : z ∈ downTrials r) (l : List ι) :
    candidates ((downward r (dims ι n-rk (A.val ⊔ B.val))).offered z) l ≤
      amount n l.length h := by
  have := o.central_range
  have hz' := down_bounds hz
  apply (o.down_candidates q A B hz' l).trans
  apply amount_le <;> omega

theorem up_le [CharZero K] (o : Ordinary r) (b : (r none).toNat ≤ h)
    (q : Problem K ar r) (A B : Fiber ar r)
    (u : Lower ar A.val (dims ι n-rk (A.val ⊔ B.val)) X)
    (hz : z ∈ capTrials r) (l : List ι) :
    candidates ((upward r (rk (A.val ⊓ B.val)+rk X)).offered z) l ≤
      amount n l.length h := by
  have := o.central_range
  have hz' := cap_bounds hz
  apply (o.up_candidates q A B u hz'.1 l).trans
  apply amount_le <;> omega


end ThreePlane.Compute.LR.Fast
