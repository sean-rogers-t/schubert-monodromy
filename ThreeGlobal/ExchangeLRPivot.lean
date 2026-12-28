module

public import ThreeGlobal.ExchangeLRPlan

/-!
# Removing one label before the signed expansion

Single out the gap A. If the remaining gaps sum to A+2h, take the
coefficient at h on those labels alone. Any shift b+1 for b ≥ h
passes the left endpoint. The denominator still sees the original
number of remaining labels.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Pivot

open Signed

/-- Noncentral version of the signed coefficient formula. The shift
is allowed to be negative. -/
theorem weight (A : ℕ) (l : List ℕ) (ne : l ≠ []) (x : ℤ)
    (hx : (l.sum : ℤ) = A+2*x) :
    value l x = (count (A :: l) : ℤ) := by
  match l with
  | [] => contradiction
  | [a] =>
    simp only [List.sum_cons,List.sum_nil,add_zero] at hx
    rw [count_pair]
    simp only [value,List.length_cons,List.length_nil,diff,kernel]
    split_ifs <;> omega
  | 0 :: b :: l =>
    rw [value_zero,count_perm (List.Perm.swap 0 A _),count_zero_cons]
    exact weight A (b :: l) (by simp) x (by simpa only [List.sum_cons,zero_add] using hx)
  | (a+1) :: 0 :: l =>
    have p := List.Perm.swap 0 (a+1) l
    rw [value_perm p,count_perm (p.cons A),value_zero,count_perm (List.Perm.swap 0 A _),
      count_zero_cons]
    exact weight A ((a+1) :: l) (by simp) x
      (by simpa only [List.sum_cons,zero_add] using hx)
  | (a+1) :: (b+1) :: l =>
    simp only [List.sum_cons] at hx
    have turn (a b : ℕ) : (A :: a :: b :: l).Perm (a :: b :: A :: l) :=
      (List.Perm.swap a A _).trans ((List.Perm.swap b A _).cons a)
    rw [value_step,count_perm (turn _ _),count_step,Nat.cast_add,
      count_perm (List.Perm.swap A (a+b+2) _),count_perm (turn a b).symm]
    exact congrArg₂ (· + ·)
      (weight A ((a+b+2) :: l) (by simp) x (by rw [List.sum_cons]; omega))
      (weight A (a :: b :: l) (by simp) (x-1) (by simp only [List.sum_cons]; omega))
termination_by l.length + l.sum
decreasing_by all_goals simp only [List.length_cons,List.sum_cons]; omega

theorem below (n : ℕ) (l : List ℕ) (x : ℤ) (hx : x < 0) :
    diff (kernel n) l x = 0 := by
  induction l generalizing x with
  | nil =>
    match n with
    | 0 => rfl
    | 1 => exact ite_eq_right (by omega)
    | _ + 2 => exact ite_eq_left hx
  | cons a l ih => rw [diff,ih x hx,ih _ (by omega),sub_zero]

def active (h : ℕ) (l : List ℕ) := l.filter (· < h)

theorem prune (n h : ℕ) (l : List ℕ) (x : ℤ) (hx : x ≤ h) :
    diff (kernel n) (active h l) x = diff (kernel n) l x := by
  unfold active
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · rw [diff,diff,ih _ hx,ih _ (by omega)]
    next big =>
      simp only [decide_eq_true_eq] at big
      rw [ih _ hx,diff,below n l (x-a-1) (by omega),sub_zero]

theorem count_active (A h : ℕ) (l : List ℕ) (ne : l ≠ []) (eq : l.sum = A+2*h) :
    diff (kernel l.length) (active h l) h = (count (A :: l) : ℤ) := by
  rw [prune _ _ _ _ le_rfl]
  exact weight A l ne h (by omega)

/-- A chamber with a single binomial answer. No distinctness or
ordering assumption is needed. -/
theorem chamber (A h : ℕ) (l : List ℕ) (len : 2 ≤ l.length) (eq : l.sum = A+2*h)
    (large : ∀ x ∈ l, h ≤ x) :
    count (A :: l) = (h+(l.length-2)).choose (l.length-2) := by
  have empty : active h l = [] := by
    simp [active,List.filter_eq_nil_iff]
    exact large
  have v := count_active A h l (by rintro rfl; simp at len) eq
  rw [empty,diff,show l.length = l.length-2+2 by omega,kernel,ite_eq_right (by omega),
    Int.toNat_natCast] at v
  exact_mod_cast v.symm

end ThreePlane.Compute.LR.Pivot
