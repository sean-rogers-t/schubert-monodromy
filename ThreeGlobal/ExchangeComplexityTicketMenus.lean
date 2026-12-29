module

public import ThreeGlobal.ExchangeComplexityTicket
public import ThreeGlobal.ExchangeComplexityStage

/-!
# One menu per label across the whole search

For each center keep the cheaper of counting all generated arms and
counting pairs of shapes. Sum over all centers by Vandermonde at
meetings and upper cuts. The lower cut contributes a full binomial row.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Packed

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm DP
open Fast.Cost.Tight (shapes shapes_bound)
open Complexity (menusAt menusAt_mono)

variable {ι : Type} {n k m d h N H : ℕ} {r : VectorZ ι n} {z : ℤ}

def menuBound (N H : ℕ) := min (menusAt N H)
  (shapes N H + 2^(min N H) + shapes N H)

theorem menuBound_exp (N H : ℕ) : menuBound N H ≤ 3 * 2^N := by
  have b := Complexity.shapes_le_exp N H
  have c : 2^(min N H) ≤ 2^N := Nat.pow_le_pow_right Nat.zero_lt_two (min_le_left ..)
  apply (min_le_right ..).trans
  omega

def quantity (T : DP.Task ι n) (S : Finset ℤ) (i : ι) :=
  ∑ z ∈ S, (pack (T.offered z) i).length

theorem quantity_le (T : DP.Task ι n) (S : Finset ℤ) (i : ι) :
    quantity T S i ≤ ∑ z ∈ S, (T.choices z i).length := by
  apply Finset.sum_le_sum
  intro z _
  apply (pack_le ..).trans
  rw [Task.offered,List.length_map]
  exact List.length_filter_le ..

variable [Fintype ι]

theorem meet_shapes (o : Ordinary r) (i : ι) :
    quantity (meetings r) (trials r) i ≤ n.choose (r none).toNat := by
  apply le_trans _ (meet_shapes_sum r o.central_range)
  apply Finset.sum_le_sum
  intro z hz
  have lim := meet_limits o.right (trial_center hz)
  have q := pack_shapes ((meetings r).offered z) i
  rw [Spec.dimensions lim.first,Spec.dimensions lim.second] at q
  exact q

theorem down_shapes (o : Ordinary r) {c : VectorZ ι n}
    (a : 0 ≤ c ∧ c ≤ dims ι n-r) (i : ι) :
    quantity (downward r c) (downTrials r) i ≤ 2^(r none).toNat := by
  rw [← Nat.sum_range_choose]
  apply le_trans _ (down_sum r (Nat.choose (r none).toNat))
  apply Finset.sum_le_sum
  intro z hz
  have lim := down_limits o.right a (down_bounds hz)
  have q := pack_shapes ((downward r c).offered z) i
  rw [Spec.dimensions lim.first,Spec.dimensions lim.second] at q
  change _ ≤ _ * Nat.choose 0 0 at q
  rwa [Nat.choose_zero_right,Nat.mul_one] at q

theorem cap_shapes (o : Ordinary r) {w : VectorZ ι n}
    (a : 0 ≤ w ∧ Inside.Increasing w) (i : ι) :
    quantity (upward r w) (capTrials r) i ≤ n.choose (r none).toNat := by
  apply le_trans _ (cap_shapes_sum r o.central_range)
  apply Finset.sum_le_sum
  intro z hz
  have lim := up_limits o.right a (cap_bounds hz).1
  have q := pack_shapes ((upward r w).offered z) i
  rw [Spec.dimensions lim.first,Spec.dimensions lim.second] at q
  change _ ≤ _ * Nat.choose 0 0 at q
  rwa [Nat.choose_zero_right,Nat.mul_one] at q

variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K]
  {ar : ι → Arrows n L} {U : Packet ι n L}

def meetLimit (n r : ℕ) := min (2^r) (n.choose r)
def downLimit (r : ℕ) := min ((r+r+1).choose (r+1)) (2^r)
def capLimit (n r : ℕ) := min ((min n (2*r)+(r+1)+1).choose (r+1+1)) (n.choose r)

theorem meet_quantity (o : Ordinary r) (i : ι) :
    quantity (meetings r) (trials r) i ≤ meetLimit n (r none).toNat :=
  le_min ((quantity_le ..).trans (o.meet_choices_sum i)) (meet_shapes o i)

omit [CharZero K] in
theorem down_quantity (o : Ordinary r) (q : Problem K ar r) (X Y : Fiber ar r) (i : ι) :
    quantity (downward r (dims ι n-rk (X.val ⊔ Y.val))) (downTrials r) i ≤
      downLimit (r none).toNat :=
  le_min ((quantity_le ..).trans (o.down_choices_sum q X Y i))
    (down_shapes o (exterior_bounds X Y) i)

theorem cap_quantity (o : Ordinary r) (q : Problem K ar r) (X Y : Fiber ar r)
    (u : Lower ar X.val (dims ι n-rk (X.val ⊔ Y.val)) U) (i : ι) :
    quantity (upward r (rk (X.val ⊓ Y.val)+rk U)) (capTrials r) i ≤
      capLimit n (r none).toNat := by
  obtain ⟨a,b,_⟩ := window_bounds q X Y u
  exact le_min ((quantity_le ..).trans (Complexity.cut_choices o q X Y u i))
    (cap_shapes o ⟨a,b⟩ i)

theorem limits_le {R : ℕ} (hr : R ≤ n) (hn : n ≤ N) (hh : R ≤ H) :
    meetLimit n R + downLimit R + capLimit n R ≤ menuBound N H := by
  have bound := shapes_bound hn hh
  unfold menuBound meetLimit downLimit capLimit
  refine le_min ?_ ?_
  · apply le_trans _ (menusAt_mono hn hh)
    exact Nat.add_le_add (Nat.add_le_add (min_le_left ..) (min_le_left ..)) (min_le_left ..)
  exact Nat.add_le_add (Nat.add_le_add (min_le_of_right_le bound)
    (min_le_of_right_le (Nat.pow_le_pow_right Nat.zero_lt_two (le_min (hr.trans hn) hh))))
    (min_le_of_right_le bound)

end ThreePlane.Compute.LR.Packed
