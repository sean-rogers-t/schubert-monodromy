module

public import ThreeGlobal.ExchangeLRDPBoundCuts

/-!
# Counting the generated entries at the cuts

For one fixed center the number of choices per arm bounds each
ticket list. Every offered ticket is combined with each stored state.
Each of the two transitions has no more outputs than its rectangle
has partitions. The bound counts candidates, including collisions,
before any are removed by the hash map.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open Product ThreePlane.Exchange.Algorithm

variable {ι : Type} {n : ℕ} {z : ℤ}

namespace Task.Limits

variable [DecidableEq ι] {T : Task ι n} {U V : ℤ} {M W : ℕ}

theorem next_le (h : T.Limits z U V) (i : ι) (hc : (T.choices z i).length ≤ M)
    (hw : (U*V).toNat ≤ W) (l : List ι) :
    (unpruned (T.offered z) i (compute transition transition (T.offered z) l)).length ≤
      M * ((l.length * W + 1) *
        ((T.first.ambient none).toNat.choose (T.first.height z) *
          (T.second.ambient none).toNat.choose (T.second.height z))^2) := by
  have e : (T.offered z i).length ≤ M := by
    rw [Task.offered,List.length_map]
    exact (List.length_filter_le _ _).trans hc
  apply (unpruned_le ..).trans
  rw [pow_two,← Nat.mul_assoc (l.length * W + 1)]
  apply Nat.mul_le_mul e
  apply Nat.mul_le_mul
  · apply (h.compute_le l).trans
    rw [← Nat.mul_assoc (l.length * W + 1)]
    gcongr
  apply (Nat.mul_le_mul (breadth_le ..) (breadth_le ..)).trans
  rw [Spec.dimensions h.first,Spec.dimensions h.second]

theorem candidates_le (h : T.Limits z U V) (hc : ∀ i, (T.choices z i).length ≤ M)
    (hw : (U*V).toNat ≤ W) (l : List ι) :
    candidates (T.offered z) l ≤ (l.length * M) * ((l.length * W + 1) *
      ((T.first.ambient none).toNat.choose (T.first.height z) *
        (T.second.ambient none).toNat.choose (T.second.height z))^2) := by
  induction l with
  | nil => simp [candidates]
  | cons i l ih =>
    rw [candidates,List.length_cons,Nat.succ_mul l.length M,Nat.add_comm _ M,Nat.add_mul]
    apply (Nat.add_le_add (h.next_le i (hc i) hw l) ih).trans
    gcongr <;> omega

end Task.Limits

variable [Fintype ι] [DecidableEq ι] {r : VectorZ ι n}
    {K L : Type} [Field K] [Field L] [Algebra K L]
    {ar : ι → Arrows n L} {U : Packet ι n L}

theorem Ordinary.down_candidates (o : Ordinary r) (q : Problem K ar r) (X Y : Fiber ar r)
    (hz : 0 ≤ z ∧ z ≤ r none) (l : List ι) :
    candidates ((downward r (dims ι n - rk (X.val ⊔ Y.val))).offered z) l ≤
      (l.length * (z.toNat + (r none).toNat).choose (r none).toNat) *
        ((l.length * (n^2/4) + 1) * ((r none).toNat.choose z.toNat)^2) := by
  have e := exterior_bounds X Y
  apply ((down_limits o.right e hz).candidates_le (fun i => o.down_choices q X Y i hz.1)
    (down_span e hz) l).trans
  change _ * (_ * (_ * Nat.choose 0 0)^2) ≤ _
  rw [Nat.choose_zero_right,Nat.mul_one]
  exact le_rfl

theorem Ordinary.up_candidates [CharZero K] (o : Ordinary r) (q : Problem K ar r)
    (X Y : Fiber ar r) (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U)
    (hz : r none ≤ z ∧ z ≤ n) (l : List ι) :
    candidates ((upward r (rk (X.val ⊓ Y.val) + rk U)).offered z) l ≤
      (l.length * (z.toNat + ((r none).toNat+1)).choose ((r none).toNat+1)) *
        ((l.length * (n^2/2) + 1) * (((n : ℤ)-r none).toNat.choose (z-r none).toNat)^2) := by
  obtain ⟨a,b,d⟩ := window_bounds q X Y u
  have hw := up_span (w := rk (X.val ⊓ Y.val) + rk U) ⟨a _,d⟩ hz
  apply ((up_limits o.right ⟨a,b⟩ hz).candidates_le
    (fun i => o.up_choices q X Y u i ((o.nonneg none).trans hz.1)) hw l).trans
  change _ * (_ * (_ * Nat.choose 0 0)^2) ≤ _
  rw [Nat.choose_zero_right,Nat.mul_one]
  exact le_rfl

end ThreePlane.Compute.LR.DP
