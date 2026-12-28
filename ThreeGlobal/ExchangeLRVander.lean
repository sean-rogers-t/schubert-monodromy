module

public import ThreeGlobal.ExchangeLRSignedBase

/-!
# Signed Vandermonde identity for two-row coefficients

Each additional unit shift takes the difference of consecutive degrees.
Pascal's rule computes this difference on both sides.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed.MITM

theorem vandermonde (x q d : ℕ) (h : q ≤ x) :
    (↑((x - q + d).choose d) : ℤ) =
      ∑ i ∈ Finset.range (d+1), (-1 : ℤ)^i * (q.choose i : ℤ) *
        ((x + (d-i)).choose (d-i) : ℤ) := by
  let F (q d i : ℕ) : ℤ :=
    (-1 : ℤ)^i * (q.choose i : ℤ) * ((x + (d-i)).choose (d-i) : ℤ)
  change _ = ∑ i ∈ Finset.range (d+1), F q d i
  induction q generalizing d with
  | zero =>
    rw [Finset.sum_range_succ']
    simp [F]
  | succ q ih =>
    cases d with
    | zero => simp [F]
    | succ d =>
      have hq : q ≤ x := Nat.le_of_succ_le h
      have head : F (q+1) (d+1) 0 = F q (d+1) 0 := by simp [F]
      have step (i : ℕ) : F (q+1) (d+1) (i+1) = -F q d i + F q (d+1) (i+1) := by
        dsimp only [F]
        rw [Nat.choose_succ_succ' q i, Int.natCast_add, mul_add, add_mul,
          Nat.add_sub_add_right, pow_succ, mul_neg_one, neg_mul, neg_mul]
      rw [Finset.sum_range_succ', head]
      simp only [step, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [add_assoc, ← Finset.sum_range_succ' (F q (d+1)), ← ih d hq, ← ih (d+1) hq,
        ← Nat.add_assoc (x-q) d 1, Nat.choose_succ_succ' (x-q+d) d, Int.natCast_add,
        neg_add_cancel_left, show x-q+d = x-(q+1)+(d+1) by omega]

end ThreePlane.Compute.LR.Signed.MITM
