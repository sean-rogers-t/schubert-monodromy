module

public import ThreeGlobal.ExchangeLRHybrid

/-! Per-multiplier and degree bounds for adaptive multiplication. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Hybrid

variable {k m : ℕ}

theorem width_le (k m : ℕ) : width k m ≤ (k+m).choose k := by
  unfold width
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [Nat.succ_sub_one,Nat.succ_add,Nat.choose_succ_succ]
    omega

theorem layer_bound (k m b : ℕ) :
    (bucket (group (parts k m)) b).length ≤ width k m := by
  cases k with
  | zero => exact bucket_length 0 m _
  | succ k => exact bucket_length_succ k m _

def additions (y : Part k m) (b : ℕ) : ℕ :=
  if prefer y then Range.charge (index k m) b k y else Product.additions y b

theorem additions_min (y : Part k m) (b : ℕ) :
    additions y b ≤ min (Create.branchFactor (height y) * Range.cap k m (width k m))
      (2 * (k+m).choose k * width k m ^ 2) := by
  rw [additions]
  split
  next h =>
    rw [min_eq_left h]
    exact Range.charge_le (index k m) b
      (layer_bound k m) k y (short y)
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    exact (additions_le_width (layer_bound k m) y b).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (workRows_le y)))

theorem branchMono : Monotone Create.branchFactor := by
  apply monotone_nat_of_le_succ
  intro a
  rw [Create.branchFactor]
  split
  next h => subst a; decide
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos Nat.zero_lt_two))

def budget (k m : ℕ) : ℕ :=
  min (Create.branchFactor k * Range.cap k m (width k m)) (2 * (k+m).choose k * width k m ^ 2)

theorem additions_le (y : Part k m) (b : ℕ) : additions y b ≤ budget k m :=
  (additions_min y b).trans (min_le_min (Nat.mul_le_mul_right _ (branchMono (height_le y))) le_rfl)

theorem budget_old (k m : ℕ) : budget k m ≤ 2 * (k+m).choose k ^ 3 := by
  apply (min_le_right ..).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width_le k m) 2)).trans
  exact le_of_eq (by ring)

theorem budget_signed (k m : ℕ) :
    budget k m ≤ 5 * 2^(k*(k-1)/2) * ((k+m+1)^(k-1))^2 :=
  (min_le_left ..).trans ((Nat.mul_le_mul_left _ (Range.cap_le ..)).trans
    (Create.budget_le_pow k m))

def total : List (Part k m) → ℕ → ℕ
  | [], _ => 0
  | y :: ys, b => additions y b + total ys (b + size y)

theorem total_le (l : List (Part k m)) (b : ℕ) :
    total l b ≤ l.length * budget k m := by
  induction l generalizing b with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _) (additions_le x b)

def degreeAdditions (l : List (Part k m)) : ℕ :=
  match arrange l with
  | _ :: x :: xs => total xs (size x)
  | _ => 0

theorem degreeAdditions_budget (l : List (Part k m)) :
    degreeAdditions l ≤ (l.length - 2) * budget k m := by
  rw [degreeAdditions]
  split
  next _ x xs h =>
    have e := (arrange_perm l).length_eq
    rw [h,List.length_cons,List.length_cons] at e
    rw [show l.length - 2 = xs.length by omega]
    exact total_le _ _
  exact Nat.zero_le _

theorem degreeAdditions_le (l : List (Part k m)) :
    degreeAdditions l ≤ (l.length - 2) * (2 * (k+m).choose k ^ 3) :=
  (degreeAdditions_budget l).trans (Nat.mul_le_mul_left _ (budget_old k m))

end ThreePlane.Compute.LR.Product.Hybrid
