module

public import ThreeGlobal.ExchangeLRSignedBase

/-!
# A repeated finite difference as a single binomial sum

Stream the entries of one Pascal row using exact divisions. The same
traversal can evaluate a signed sum or count the calls to its argument.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Signed

variable {α : Type} [AddCommMonoid α]

/-- With `r+1` entries left and index `i`, the full row number is `r+i`.
Advance the coefficient by multiplying by `r/(i+1)` before changing sign. -/
def sweep (scale : ℤ → α → α) (g : ℤ → α) (a : ℕ) :
    ℕ → ℕ → ℕ → ℤ → ℤ → α → α
  | 0, _, _, _, _, total => total
  | r+1, i, c, s, x, total =>
    sweep scale g a r (i+1) (c*r/(i+1)) (-s) (x-a-1) (total + scale (s*c) (g x))

def block (scale : ℤ → α → α) (g : ℤ → α) (a n : ℕ) (x : ℤ) : α :=
  sweep scale g a (n+1) 0 1 1 x 0

def summand (scale : ℤ → α → α) (g : ℤ → α) (a n : ℕ) (x : ℤ) (i : ℕ) : α :=
  scale ((-1 : ℤ)^i * n.choose i) (g (x - i * ((a : ℤ)+1)))

private theorem shift (x : ℤ) (a i : ℕ) :
    x - (i : ℤ) * (a+1 : ℤ) - a - 1 = x - ((i+1 : ℕ) : ℤ) * (a+1 : ℤ) := by
  rw [Int.natCast_add_one, add_mul, one_mul]
  omega

private theorem sweep_eq (scale : ℤ → α → α) (g : ℤ → α) (a n : ℕ) (x : ℤ)
    (r i : ℕ) (h : i+r = n+1) (total : α) :
    sweep scale g a r i (n.choose i) ((-1)^i) (x - i * ((a : ℤ)+1)) total =
      total + ∑ j ∈ Finset.range r, summand scale g a n x (i+j) := by
  induction r generalizing i total with
  | zero => simp [sweep]
  | succ r ih =>
    have next : n.choose i * r / (i+1) = n.choose (i+1) := by
      rw [show r = n-i by omega, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
    have flip : -((-1 : ℤ)^i) = (-1)^(i+1) := by rw [pow_succ, mul_neg_one]
    rw [sweep, next, flip, shift, ih (i+1) (by omega), Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.succ_add, Nat.add_succ, summand]
    rw [add_assoc, add_comm (scale _ _)]

theorem block_eq (scale : ℤ → α → α) (g : ℤ → α) (a n : ℕ) (x : ℤ) :
    block scale g a n x = ∑ i ∈ Finset.range (n+1), summand scale g a n x i := by
  simpa [block] using sweep_eq scale g a n x (n+1) 0 (Nat.zero_add _) 0

private theorem pascal (g : ℤ → ℤ) (a n : ℕ) (x : ℤ) (i : ℕ) :
    summand (· * ·) g a (n+1) x (i+1) =
      summand (· * ·) g a n x (i+1) - summand (· * ·) g a n (x-a-1) i := by
  have eq : x - (a : ℤ) - 1 - i * ((a : ℤ)+1) =
      x - ((i+1 : ℕ) : ℤ) * (a+1 : ℤ) := by rw [← shift]; omega
  unfold summand
  rw [eq]
  simp only [Nat.choose_succ_succ', Int.natCast_add, pow_succ, mul_neg_one,
    neg_mul, mul_add, add_mul]
  omega

theorem block_succ (g : ℤ → ℤ) (a n : ℕ) (x : ℤ) :
    block (· * ·) g a (n+1) x =
      block (· * ·) g a n x - block (· * ·) g a n (x-a-1) := by
  have tail : (∑ i ∈ Finset.range (n+1), summand (· * ·) g a n x (i+1)) +
      summand (· * ·) g a n x 0 = ∑ i ∈ Finset.range (n+1), summand (· * ·) g a n x i := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ]
    simp [summand]
  have base : summand (· * ·) g a (n+1) x 0 = summand (· * ·) g a n x 0 := by
    simp [summand]
  rw [block_eq, block_eq, block_eq, Finset.sum_range_succ', base]
  simp only [pascal, Finset.sum_sub_distrib]
  omega

theorem block_diff (f : ℤ → ℤ) (l : List ℕ) (a n : ℕ) (x : ℤ) :
    block (· * ·) (diff f l) a n x = diff f (List.replicate n a ++ l) x := by
  induction n generalizing x with
  | zero => simp [block_eq, summand]
  | succ n ih =>
    rw [block_succ, ih, ih, List.replicate_succ, List.cons_append, diff]

end ThreePlane.Compute.LR.Signed
