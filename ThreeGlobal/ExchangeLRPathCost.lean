module

public import ThreeGlobal.ExchangeLRPathScan
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Work bounds for unrestricted two-row counts

We count the summands of the direct array recurrence and the iterations
of the incremental recurrence. These are arithmetic work bounds, with
input size measured by the number of labels plus the total unary weight.
The entry bound also controls the bit lengths of the stored counts.
We make no claim about compiler, allocator, or wall-clock costs.
-/

@[expose] public section
namespace ThreePlane.Compute.LR

/-- Exactly one summand for each term read in the direct array recurrence,
including reads outside the range of nonzero values. -/
def terms : List ℕ → ℕ
  | [] => 0
  | a :: t =>
    (∑ r ∈ Finset.range ((table t).size + a), (min r a + 1)) + terms t

theorem terms_le (t : List ℕ) : terms t ≤ (t.sum + 1) * (t.sum + t.length) := by
  induction t with
  | nil => simp [terms]
  | cons a t ih =>
    rw [terms, size_table, List.sum_cons, List.length_cons]
    have h : ∑ r ∈ Finset.range (t.sum + 1 + a), (min r a + 1) ≤
        (a + t.sum + 1) * (a+1) := by
      refine (Finset.sum_le_sum (fun r _ => Nat.add_le_add_right (min_le_right r a) 1)).trans ?_
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have e := ih.trans (Nat.mul_le_mul_right _ (by omega : t.sum + 1 ≤ a + t.sum + 1))
    have g := Nat.add_le_add h e
    rw [← Nat.mul_add, show a + 1 + (t.sum + t.length) =
      a + t.sum + (t.length + 1) by omega] at g
    exact g

/-- The same fold as `fastTable`, recording the exact number of iterations
passed to `scan`. Each iteration creates one entry. -/
def meteredTable (t : List ℕ) : Array ℕ × ℕ :=
  t.reverse.foldl (fun z a =>
    let n := z.1.size + a
    (scan z.1 a n, z.2 + n)) (#[1], 0)

theorem metered_cons (a : ℕ) (t : List ℕ) :
    meteredTable (a :: t) =
      (scan (meteredTable t).1 a ((meteredTable t).1.size + a),
       (meteredTable t).2 + ((meteredTable t).1.size + a)) := by
  simp [meteredTable]

theorem metered_eq (t : List ℕ) : (meteredTable t).1 = fastTable t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [metered_cons]
    simp [ih, fastTable]

theorem iterations_le (t : List ℕ) : (meteredTable t).2 ≤ (t.sum + 1) * t.length := by
  induction t with
  | nil => simp [meteredTable]
  | cons a t ih =>
    rw [metered_cons, metered_eq, fastTable_eq, size_table, List.sum_cons,
      List.length_cons, Nat.mul_succ]
    exact Nat.add_le_add
      (ih.trans (Nat.mul_le_mul_right _ (by omega))) (by omega)

theorem coeff_le_pow (r : ℕ) (t : List ℕ) : coeff r t ≤ 2 ^ t.sum := by
  induction t generalizing r with
  | nil => rw [coeff_nil]; split <;> simp
  | cons a t ih =>
    rw [coeff_cons, List.sum_cons, Nat.pow_add]
    refine (Finset.sum_le_sum (fun i _ => ih (r+a-2*i))).trans ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    apply Nat.mul_le_mul_right
    exact Nat.lt_of_le_of_lt (min_le_right _ _) (show a < 2^a from Nat.lt_two_pow_self)

theorem fastTable_bound (t : List ℕ) (r : ℕ) : read (fastTable t) r ≤ 2 ^ t.sum := by
  rw [fastTable_eq]
  exact coeff_le_pow r t

theorem fastCount_bound (t : List ℕ) : fastCount t ≤ 2 ^ t.sum :=
  fastTable_bound t 0

end ThreePlane.Compute.LR
