module

public import ThreeGlobal.ExchangeLRDPBoundSums

/-!
# Aggregate numbers of entries in the compressed lists

The bounds apply after every prefix of the computation. They sum
over all possible centers even when an earlier trial succeeds.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open Product ThreePlane.Exchange.Algorithm

variable {ι : Type} [Fintype ι] {n : ℕ} {r c : VectorZ ι n}

theorem Ordinary.central_range (o : Ordinary r) : 0 ≤ r none ∧ r none ≤ n := by
  obtain ⟨_,_,⟨P⟩⟩ := o.copy
  have hi : rk P.val ≤ dims ι n :=
    (rk_mono (show P.val ≤ ⊤ from le_top)).trans_eq rk_top
  exact ⟨o.nonneg none,(P.property.2.symm.le.trans hi) none⟩

variable [DecidableEq ι] {K L : Type} [Field K] [Field L] [Algebra K L]
    {ar : ι → Arrows n L} {U : Packet ι n L}

/-- The same shape bound as for a single meeting holds across
the entire interval of meeting dimensions. -/
theorem Ordinary.meet_compute_sum (o : Ordinary r) (l : List ι) :
    (∑ z ∈ trials r, (compute transition transition ((meetings r).offered z) l).length) ≤
      (l.length * (n^2/4) + 1) * n.choose (r none).toNat := by
  apply le_trans _ (Nat.mul_le_mul_left _ (meet_shapes_sum r o.central_range))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  have h := trial_center hz
  apply ((meet_limits o.right h).compute_le l).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ (meet_span h)) le_rfl)

theorem Ordinary.down_compute_sum (o : Ordinary r) (X Y : Fiber ar r) (l : List ι) :
    (∑ z ∈ downTrials r, (compute transition transition
      ((downward r (dims ι n - rk (X.val ⊔ Y.val))).offered z) l).length) ≤
      (l.length * (n^2/4) + 1) * 2^(r none).toNat := by
  apply (Finset.sum_le_sum fun _ hz => o.down_compute X Y (down_bounds hz) l).trans
  rw [← Finset.mul_sum,← Nat.sum_range_choose]
  exact Nat.mul_le_mul_left _ (down_sum r (Nat.choose (r none).toNat))

theorem Ordinary.up_compute_sum (o : Ordinary r) (q : Problem K ar r) (X Y : Fiber ar r)
    (u : Lower ar X.val c U) (l : List ι) :
    (∑ z ∈ upTrials r, (compute transition transition
      ((upward r (rk (X.val ⊓ Y.val) + rk U)).offered z) l).length) ≤
      (l.length * (n^2/2) + 1) * 2^((n : ℤ)-r none).toNat := by
  apply (Finset.sum_le_sum fun _ hz => o.up_compute q X Y u (up_bounds hz) l).trans
  rw [← Finset.mul_sum,← Nat.sum_range_choose]
  exact Nat.mul_le_mul_left _ (up_sum r (Nat.choose ((n : ℤ)-r none).toNat))

theorem Ordinary.cap_compute_sum (o : Ordinary r) (q : Problem K ar r) (X Y : Fiber ar r)
    (u : Lower ar X.val c U) (l : List ι) :
    (∑ z ∈ capTrials r, (compute transition transition
      ((upward r (rk (X.val ⊓ Y.val) + rk U)).offered z) l).length) ≤
      (l.length * (n^2/2) + 1) * n.choose (r none).toNat := by
  apply (Finset.sum_le_sum fun _ hz => o.up_compute q X Y u (cap_bounds hz).1 l).trans
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (cap_shapes_sum r o.central_range)

end ThreePlane.Compute.LR.DP
