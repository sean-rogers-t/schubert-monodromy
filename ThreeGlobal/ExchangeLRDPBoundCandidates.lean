module

public import ThreeGlobal.ExchangeLRDPBoundStores

/-!
# Summed work bounds at both cuts

The lower cut tests heights from zero to `R`. The upper cut tests
heights above `R`, with an optional ceiling of `2R`. Each list
length counts complete arm assignments before validity filtering.
The candidate counts are after that filtering and before compression.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open Product ThreePlane.Exchange.Algorithm

variable {ι : Type} {n : ℕ} {r : VectorZ ι n}

private theorem weighted {S : Finset ℤ} {M B D A : ℕ} {f g u : ℤ → ℕ}
    (b : ∀ x ∈ S, f x ≤ A * g x * (B * u x ^ 2)) (m : ∀ x ∈ S, g x ≤ M)
    (s : (∑ x ∈ S, u x ^ 2) ≤ D) :
    (∑ x ∈ S, f x) ≤ A * M * (B * D) := by
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ s))
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun x hx => (b x hx).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (m x hx)))

private theorem squares {S : Finset ℤ} {D : ℕ} {u : ℤ → ℕ}
    (s : (∑ x ∈ S, u x) ≤ D) : (∑ x ∈ S, u x ^ 2) ≤ D^2 := by
  simp only [pow_two]
  apply le_trans _ (Nat.mul_le_mul s s)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun x hx => Nat.mul_le_mul_left _
    (Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) hx)

variable [Fintype ι] {K L : Type} [Field K] [Field L] [Algebra K L]
    {ar : ι → Arrows n L} {U : Packet ι n L}

theorem Ordinary.down_choices_sum (o : Ordinary r) (q : Problem K ar r) (X Y : Fiber ar r)
    (i : ι) :
    (∑ z ∈ downTrials r, (Choices.lower r (dims ι n - rk (X.val ⊔ Y.val)) z i).length) ≤
      ((r none).toNat + (r none).toNat + 1).choose ((r none).toNat+1) := by
  apply (Finset.sum_le_sum fun _ hz => o.down_choices q X Y i (down_bounds hz).1).trans
  rw [← Nat.sum_range_add_choose]
  exact down_sum r (fun x => (x + (r none).toNat).choose (r none).toNat)

theorem Ordinary.up_choices_sum [CharZero K] (o : Ordinary r) (q : Problem K ar r)
    (X Y : Fiber ar r) (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U) (i : ι) :
    (∑ z ∈ upTrials r, (Choices.upper r (rk (X.val ⊓ Y.val) + rk U) z i).length) ≤
      (n + ((r none).toNat+1) + 1).choose ((r none).toNat+1+1) := by
  apply (Finset.sum_le_sum fun _ hz => o.up_choices q X Y u i
    ((o.nonneg none).trans (up_bounds hz).1)).trans
  rw [← Nat.sum_range_add_choose]
  exact sum_toNat (fun _ h => ⟨(o.nonneg none).trans (up_bounds h).1,
    by have := up_bounds h; omega⟩) (fun x => (x + ((r none).toNat+1)).choose ((r none).toNat+1))

theorem Ordinary.cap_choices_sum [CharZero K] (o : Ordinary r) (q : Problem K ar r)
    (X Y : Fiber ar r) (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U) (i : ι) :
    (∑ z ∈ capTrials r, (Choices.upper r (rk (X.val ⊓ Y.val) + rk U) z i).length) ≤
      (2*(r none).toNat + ((r none).toNat+1) + 1).choose ((r none).toNat+1+1) := by
  apply (Finset.sum_le_sum fun _ hz => o.up_choices q X Y u i
    ((o.nonneg none).trans (cap_bounds hz).1.1)).trans
  rw [← Nat.sum_range_add_choose]
  exact sum_toNat (fun _ h => ⟨(o.nonneg none).trans (cap_bounds h).1.1,
    by have := cap_bounds h; omega⟩) (fun x => (x + ((r none).toNat+1)).choose ((r none).toNat+1))

variable [DecidableEq ι]

theorem Ordinary.down_candidates_sum (o : Ordinary r) (q : Problem K ar r) (X Y : Fiber ar r)
    (l : List ι) :
    (∑ z ∈ downTrials r, candidates ((downward r (dims ι n - rk (X.val ⊔ Y.val))).offered z) l)
      ≤ (l.length * ((r none).toNat + (r none).toNat).choose (r none).toNat) *
        ((l.length * (n^2/4) + 1) * (2*(r none).toNat).choose (r none).toNat) := by
  refine weighted (g := fun z => (z.toNat + (r none).toNat).choose (r none).toNat)
    (u := fun z => (r none).toNat.choose z.toNat)
    (fun _ hz => o.down_candidates q X Y (down_bounds hz) l) ?_ ?_
  · intro z hz
    exact Nat.choose_le_choose _ (Nat.add_le_add (Int.toNat_le_toNat (down_bounds hz).2) le_rfl)
  rw [← Nat.sum_range_choose_sq]
  exact down_sum r (fun x => ((r none).toNat.choose x)^2)

theorem Ordinary.up_candidates_sum [CharZero K] (o : Ordinary r) (q : Problem K ar r)
    (X Y : Fiber ar r) (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U) (l : List ι) :
    (∑ z ∈ upTrials r, candidates ((upward r (rk (X.val ⊓ Y.val) + rk U)).offered z) l)
      ≤ (l.length * (n + ((r none).toNat+1)).choose ((r none).toNat+1)) *
        ((l.length * (n^2/2) + 1) * (2*((n : ℤ)-r none).toNat).choose ((n : ℤ)-r none).toNat) := by
  refine weighted (g := fun z => (z.toNat + ((r none).toNat+1)).choose ((r none).toNat+1))
    (u := fun z => ((n : ℤ)-r none).toNat.choose (z-r none).toNat)
    (fun _ hz => o.up_candidates q X Y u (up_bounds hz) l) ?_ ?_
  · intro z hz
    exact Nat.choose_le_choose _ (Nat.add_le_add (by have := up_bounds hz; omega) le_rfl)
  rw [← Nat.sum_range_choose_sq]
  exact up_sum r (fun x => (((n : ℤ)-r none).toNat.choose x)^2)

theorem Ordinary.cap_candidates_sum [CharZero K] (o : Ordinary r) (q : Problem K ar r)
    (X Y : Fiber ar r) (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U) (l : List ι) :
    (∑ z ∈ capTrials r, candidates ((upward r (rk (X.val ⊓ Y.val) + rk U)).offered z) l)
      ≤ (l.length * (2*(r none).toNat + ((r none).toNat+1)).choose ((r none).toNat+1)) *
        ((l.length * (n^2/2) + 1) * (n.choose (r none).toNat)^2) := by
  refine weighted (g := fun z => (z.toNat + ((r none).toNat+1)).choose ((r none).toNat+1))
    (u := fun z => ((n : ℤ)-r none).toNat.choose (z-r none).toNat)
    (fun _ hz => o.up_candidates q X Y u (cap_bounds hz).1 l) ?_
    (squares (cap_shapes_sum r o.central_range))
  intro z hz
  exact Nat.choose_le_choose _ (Nat.add_le_add (by have := cap_bounds hz; omega) le_rfl)

end ThreePlane.Compute.LR.DP
