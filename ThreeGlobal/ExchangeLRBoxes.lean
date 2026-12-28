module

public import ThreeGlobal.ExchangeLRMargins
public import ThreeGlobal.ExchangeLRSignedDiff

/-! Counting tables by the signed kernel. One finite difference
corresponds to imposing one column bound. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Margins

open Signed

private theorem telescope (xs : List ℕ) (s : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, diff (kernel (xs.length+1)) xs (s-i) =
      diff (kernel (xs.length+2)) xs s - diff (kernel (xs.length+2)) xs (s-n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,← diff_step xs.length xs (s-n),
      Int.natCast_add_one,← sub_sub]
    omega

private theorem below (d : ℕ) (xs : List ℕ) (s : ℤ) (neg : s < 0) :
    diff (kernel (d+2)) xs s = 0 := by
  induction xs generalizing s with
  | nil => rw [diff,kernel,ite_eq_left neg]
  | cons a xs ih => rw [diff,ih _ neg,ih _ (by omega),sub_zero]

theorem inclusion (xs : List ℕ) (s : ℕ) :
    (Nat.card (Tables s xs) : ℤ) = diff (kernel (xs.length+1)) xs s := by
  induction xs generalizing s with
  | nil =>
    rw [Tables,List.length_nil,Nat.zero_add,diff,kernel]
    split <;> simp_all [Nat.card_eq_fintype_card]
  | cons a xs ih =>
    rw [Tables,Nat.card_sigma,Nat.cast_sum,List.length_cons,diff]
    trans ∑ i ∈ Finset.range (min s a+1), diff (kernel (xs.length+1)) xs ((s : ℤ)-i)
    · rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih,Int.ofNat_sub (by have := i.isLt; omega)]
    rw [telescope]
    congr 1
    by_cases sa : a ≤ s
    · rw [min_eq_right sa,Int.natCast_add_one,← sub_sub]
    rw [below _ _ _ (by omega),below _ _ _ (by omega)]

end ThreePlane.Compute.LR.Margins
