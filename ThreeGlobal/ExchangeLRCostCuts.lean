module

public import ThreeGlobal.ExchangeLRCost

/-! All attempted pairs of tickets and states at each of the three searches. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast.Cost

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open DP
variable [Fintype ι] [DecidableEq ι] {h b : ℕ} {z : ℤ} {f : Fee}

theorem meet_bill (hf : Fits f n h b) (o : Ordinary r) (hr : (r none).toNat ≤ h)
    (hz : z ∈ trials r) (l : List ι) :
    bill f ((meetings r).offered z) l ≤ amount n l.length h * (1+b+b) := by
  have hc := o.central_range
  have hit := trial_center hz
  have ht := meet_center hit
  have p := meet_limits o.right hit
  apply bill_le hf
  · rw [Spec.dimensions p.first]
    change (r none).toNat ≤ n ∧ z.toNat ≤ h
    omega
  · rw [Spec.dimensions p.second]
    change ((n : ℤ)-r none).toNat ≤ n ∧ (r none-z).toNat ≤ h
    omega
  · intro i
    rw [Task.offered,List.length_map]
    apply (List.length_filter_le ..).trans
    apply (o.meet_choices i hz).trans
    apply choose_small <;> omega
  intro u
  exact (o.meet_compute hz u).trans (holding_le (by omega) (by omega) hr _)

theorem down_bill (hf : Fits f n h b) (o : Ordinary r) (hr : (r none).toNat ≤ h)
    (q : Problem K ar r) (A B : Fiber ar r) (hz : z ∈ downTrials r) (l : List ι) :
    bill f ((downward r (dims ι n-rk (A.val ⊔ B.val))).offered z) l ≤
      amount n l.length h * (1+b+b) := by
  have hc := o.central_range
  have hit := down_bounds hz
  have p := down_limits o.right (exterior_bounds A B) hit
  apply bill_le hf
  · rw [Spec.dimensions p.first]
    change (r none).toNat ≤ n ∧ z.toNat ≤ h
    omega
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · intro i
    rw [Task.offered,List.length_map]
    apply (List.length_filter_le ..).trans
    apply (o.down_choices q A B i hit.1).trans
    apply choose_small <;> omega
  intro u
  apply (o.down_compute A B hit u).trans
  apply holding_le <;> omega

theorem up_bill [CharZero K] (hf : Fits f n h b) (o : Ordinary r) (hr : (r none).toNat ≤ h)
    (q : Problem K ar r) (A B : Fiber ar r)
    (u : Lower ar A.val (dims ι n-rk (A.val ⊔ B.val)) X)
    (hz : z ∈ capTrials r) (l : List ι) :
    bill f ((upward r (rk (A.val ⊓ B.val)+rk X)).offered z) l ≤
      amount n l.length h * (1+b+b) := by
  have hc := o.central_range
  have hit := cap_bounds hz
  obtain ⟨a,c,_⟩ := window_bounds q A B u
  have p := up_limits o.right ⟨a,c⟩ hit.1
  apply bill_le hf
  · rw [Spec.dimensions p.first]
    change ((n : ℤ)-r none).toNat ≤ n ∧ (z-r none).toNat ≤ h
    omega
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · intro i
    rw [Task.offered,List.length_map]
    apply (List.length_filter_le ..).trans
    apply (o.up_choices q A B u i (by omega)).trans
    apply choose_small <;> omega
  intro l'
  apply (o.up_compute q A B u hit.1 l').trans
  apply holding_le <;> omega


end ThreePlane.Compute.LR.Fast.Cost
