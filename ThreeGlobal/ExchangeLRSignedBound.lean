module

public import ThreeGlobal.ExchangeLRSigned
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Magnitudes in the signed two-row calculation

The kernel order stays fixed as shifts are removed. Each difference
costs at most a factor of two in absolute value. A whole Pascal row has
the same bound even before cancellation, so it controls every running
total in a block as well as the final signed result.
The bit counts below use one bit for zero and exclude the sign. They
measure the integers involved, without estimating the cost of arithmetic.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed

theorem kernel_bound (n S : ℕ) (x : ℤ) (hx : x ≤ S) :
    (kernel n x).natAbs ≤ (S+n+1)^(n-2) := by
  match n with
  | 0 => simp [kernel]
  | 1 => rw [kernel]; split <;> simp
  | d+2 =>
    rw [kernel]
    split
    · exact Nat.zero_le _
    rw [Int.natAbs_natCast, Nat.add_sub_cancel]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)

/-- No lower bound on the evaluation point is needed. -/
theorem diff_bound (n : ℕ) (l : List ℕ) (S : ℕ) (x : ℤ) (hx : x ≤ S) :
    (diff (kernel n) l x).natAbs ≤ 2^l.length * (S+n+1)^(n-2) := by
  induction l generalizing x with
  | nil => simpa [diff] using kernel_bound n S x hx
  | cons a l ih =>
    rw [diff, List.length_cons, pow_succ', mul_assoc, two_mul]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (ih _ hx) (ih _ (by omega)))

theorem grouped_bound (n : ℕ) (l : List ℕ) (S : ℕ) (x : ℤ) (hx : x ≤ S) :
    (grouped (kernel n) l x).natAbs ≤ 2^l.length * (S+n+1)^(n-2) := by
  rw [grouped_eq]
  exact diff_bound n l S x hx

/-- Bound the two products used by `Nat.fast_choose` for the kernel,
including each partial product before the final division. -/
theorem kernel_products_bound (n S : ℕ) (x : ℤ) (hx : x ≤ S) (i : ℕ) (hi : i ≤ n-2) :
    (x.toNat + (n-2)).descFactorial i ≤ (S+n+1)^(n-2) ∧
    i.factorial ≤ (S+n+1)^(n-2) := by
  have up := Nat.pow_le_pow_right (show 0 < S+n+1 by omega) hi
  constructor
  · exact (Nat.descFactorial_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega) i).trans up)
  exact i.factorial_le_pow.trans ((Nat.pow_le_pow_left (by omega) i).trans up)

/-- The numerator in the exact division used to advance one Pascal entry. -/
theorem numerator_bound (m i : ℕ) : m.choose i * (m-i) ≤ 2^m * m :=
  Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.sub_le _ _)

theorem summand_bound {g : ℤ → ℤ} {S M : ℕ}
    (h : ∀ y : ℤ, y ≤ S → (g y).natAbs ≤ M)
    (a m : ℕ) (x : ℤ) (hx : x ≤ S) (i : ℕ) :
    (summand (· * ·) g a m x i).natAbs ≤ m.choose i * M := by
  have hn : 0 ≤ (i : ℤ) * (a+1 : ℤ) := Int.mul_nonneg (by omega) (by omega)
  have hy := h (x - i * ((a : ℤ)+1)) (by omega)
  simpa [summand, Int.natAbs_mul] using Nat.mul_le_mul_left (m.choose i) hy

/-- Arbitrary partial sums, including each individual term and every prefix. -/
theorem block_partial_bound {g : ℤ → ℤ} {S M : ℕ}
    (h : ∀ y : ℤ, y ≤ S → (g y).natAbs ≤ M)
    (a m : ℕ) (x : ℤ) (hx : x ≤ S) (I : Finset ℕ) (hi : I ⊆ Finset.range (m+1)) :
    (∑ i ∈ I, summand (· * ·) g a m x i).natAbs ≤ 2^m * M := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => summand_bound h a m x hx i)).trans ?_
  refine (Finset.sum_le_sum_of_subset hi).trans ?_
  rw [← Finset.sum_mul, Nat.sum_range_choose]

theorem traverse_bound (n : ℕ) (ps : List (ℕ × ℕ)) (S : ℕ) (x : ℤ) (hx : x ≤ S) :
    (traverse (· * ·) (kernel n) ps x).natAbs ≤ 2^(expand ps).length * (S+n+1)^(n-2) := by
  induction ps generalizing x with
  | nil => simpa [traverse, expand] using kernel_bound n S x hx
  | cons p ps ih =>
    rw [traverse_cons, block_eq, expand, List.flatMap_cons, List.length_append,
      List.length_replicate, pow_add, mul_assoc]
    exact block_partial_bound ih p.1 p.2 x hx _ (Finset.Subset.refl _)

/-- Unfold the actual tail-recursive sweep up to its call at index `t`.
Its accumulator at this call is precisely the first `t` signed terms. -/
theorem sweep_after (g : ℤ → ℤ) (a m : ℕ) (x : ℤ) (t : ℕ) (ht : t ≤ m+1) :
    block (· * ·) g a m x =
      sweep (· * ·) g a (m+1-t) t (m.choose t) ((-1)^t) (x - t * ((a : ℤ)+1))
        (∑ i ∈ Finset.range t, summand (· * ·) g a m x i) := by
  induction t with
  | zero => simp [block]
  | succ t ih =>
    have step : m.choose t * (m-t) / (t+1) = m.choose (t+1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
    have shift : x - ((t+1 : ℕ) : ℤ) * (a+1 : ℤ) =
        x - (t : ℤ) * (a+1 : ℤ) - a - 1 := by
      rw [Int.natCast_add_one, add_mul, one_mul]
      omega
    rw [ih (by omega), show m+1-t = (m-t)+1 by omega, sweep, step,
      show m+1-(t+1) = m-t by omega, pow_succ, mul_neg_one, shift, Finset.sum_range_succ]
    rfl

/-- A prefix at any recursive block, measured in the original list length. -/
theorem grouped_prefix_bound (n : ℕ) (l : List ℕ) (S : ℕ) (x : ℤ) (hx : x ≤ S)
    {a m : ℕ} {ps : List (ℕ × ℕ)} (hs : ((a,m) :: ps).IsSuffix (blocks l))
    (t : ℕ) (ht : t ≤ m+1) :
    (∑ i ∈ Finset.range t,
      summand (· * ·) (traverse (· * ·) (kernel n) ps) a m x i).natAbs ≤
        2^l.length * (S+n+1)^(n-2) := by
  have len : m + (expand ps).length ≤ l.length := by
    obtain ⟨qs,hq⟩ := hs
    have h := (blocks_perm l).length_eq
    rw [← hq, expand, List.flatMap_append, List.flatMap_cons, List.length_append,
      List.length_append, List.length_replicate] at h
    unfold expand
    omega
  refine (block_partial_bound (traverse_bound n ps S) a m x hx _ (Finset.range_mono ht)).trans ?_
  rw [← mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) len)

/-- Binary size of the explicitly listed weights. Even zero uses one bit. -/
def inputBits (l : List ℕ) : ℕ := (l.map fun a => a.log2+1).sum

theorem inputBits_mono {l r : List ℕ} (h : l.Sublist r) : inputBits l ≤ inputBits r :=
  (h.map (fun a : ℕ => a.log2+1)).sum_le_sum (fun _ _ => Nat.zero_le _)

private theorem inputBits_cons (a : ℕ) (l : List ℕ) :
    inputBits (a :: l) = (a.log2+1) + inputBits l := by
  rw [inputBits, List.map_cons, List.sum_cons]
  rfl

theorem length_le_inputBits (l : List ℕ) : l.length ≤ inputBits l := by
  induction l with
  | nil => exact le_refl 0
  | cons a l ih => rw [List.length_cons, inputBits_cons]; omega

theorem base_le_pow (l : List ℕ) :
    l.sum + l.length + 1 ≤ 2^(inputBits l + 1) := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have left : a + 1 ≤ 2^(a.log2+1 + inputBits l) :=
      Nat.le_trans (Nat.lt_log2_self (n := a))
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    have right : l.sum + l.length + 1 ≤ 2^(a.log2+1 + inputBits l) :=
      ih.trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [List.sum_cons, List.length_cons, inputBits_cons, Nat.pow_succ]
    omega

private theorem log_le_of_pow {z b : ℕ} (h : z ≤ 2^b) : z.log2+1 ≤ b+1 := by
  by_cases e : z = 0
  · simp [e]
  exact Nat.succ_le_succ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le e).trans h))

/-- For the signed calculation the number of magnitude bits is at most
quadratic in the input size, even for an intermediate partial sum. -/
theorem signed_size (l : List ℕ) {z : ℕ}
    (h : z ≤ 2^l.length * (l.sum+l.length+1)^(l.length-2)) :
    z.log2+1 ≤ (inputBits l + 1)^2 := by
  have upper : z ≤ 2^(l.length + (inputBits l+1)*(l.length-2)) := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (base_le_pow l) _))
  refine (log_le_of_pow upper).trans ?_
  have len := length_le_inputBits l
  have mul := Nat.mul_le_mul_left (inputBits l + 1)
    (show l.length - 2 ≤ inputBits l by omega)
  rw [pow_two, Nat.mul_succ]
  omega

theorem numerator_size (l : List ℕ) {m : ℕ} (hm : m ≤ l.length) (i : ℕ) :
    (m.choose i * (m-i)).log2+1 ≤ 2 * inputBits l + 1 := by
  apply log_le_of_pow
  refine (numerator_bound m i).trans ?_
  have le := Nat.pow_le_pow_right Nat.zero_lt_two (hm.trans (length_le_inputBits l))
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul le (m.lt_two_pow_self.le.trans le)

theorem diff_size (l r : List ℕ) (hr : r.length ≤ l.length) (x : ℤ) (hx : x ≤ l.sum) :
    (diff (kernel l.length) r x).natAbs.log2+1 ≤ (inputBits l+1)^2 := by
  apply signed_size l
  exact (diff_bound l.length r l.sum x hx).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two hr))

theorem grouped_size (l : List ℕ) (x : ℤ) (hx : x ≤ l.sum) :
    (grouped (kernel l.length) l x).natAbs.log2+1 ≤ (inputBits l+1)^2 :=
  signed_size l (grouped_bound l.length l l.sum x hx)

theorem grouped_prefix_size (l : List ℕ) (x : ℤ) (hx : x ≤ l.sum)
    {a m : ℕ} {ps : List (ℕ × ℕ)} (hs : ((a,m) :: ps).IsSuffix (blocks l))
    (t : ℕ) (ht : t ≤ m+1) :
    (∑ i ∈ Finset.range t,
      summand (· * ·) (traverse (· * ·) (kernel l.length) ps) a m x i).natAbs.log2+1 ≤
        (inputBits l+1)^2 :=
  signed_size l (grouped_prefix_bound l.length l l.sum x hx hs t ht)

/-- The positive recurrence gives a sharper estimate for the final
answer and every entry of the parity table. -/
theorem coeff_le_input_pow (r : ℕ) (l : List ℕ) : coeff r l ≤ 2^(inputBits l) := by
  induction l generalizing r with
  | nil => rw [coeff_nil]; split <;> simp [inputBits]
  | cons a l ih =>
    rw [coeff_cons, inputBits_cons, Nat.pow_add]
    refine (Finset.sum_le_sum (fun i _ => ih (r+a-2*i))).trans ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.lt_of_le_of_lt (min_le_right _ _) Nat.lt_log2_self)

theorem fastTable_size (l : List ℕ) (r : ℕ) :
    (read (fastTable l) r).log2 + 1 ≤ inputBits l + 1 := by
  rw [fastTable_eq]
  exact log_le_of_pow (coeff_le_input_pow r l)

theorem adaptive_size (l : List ℕ) : (adaptive l).log2 + 1 ≤ inputBits l + 1 := by
  rw [adaptive_eq, count]
  exact log_le_of_pow (coeff_le_input_pow 0 l)

end ThreePlane.Compute.LR.Signed
