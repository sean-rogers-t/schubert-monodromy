module

public import ThreeGlobal.ExchangeRecoverOrder
public import ThreeGlobal.ExchangeRecoverExpand

/-!
# The order difference caused by the six-point ambiguity

Each replacement of (4,2) by two levels multiplies the image order
by two at each outer point. The total exponent is strictly smaller
than the degree on every admissible tail.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

variable {xs ys : List (ℕ × ℕ)} {a : ℕ × ℕ}

theorem towerDegree_cons (a : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    towerDegree (a :: xs) = a.1.choose a.2 * towerDegree xs := rfl

theorem multiply_order (a : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    towerOrder (a :: xs) = a.1.factorial ^ towerDegree xs * towerOrder xs := by
  cases a
  rw [towerOrder]

def orderLoss : List (ℕ × ℕ) → ℕ
  | [] => 0
  | a :: xs => if a = (4,2) then towerDegree xs + orderLoss xs else orderLoss xs

theorem expandSix_degree (xs : List (ℕ × ℕ)) :
    towerDegree (expandSix xs) = towerDegree xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [expandSix]
    split
    · subst a
      rw [towerDegree_cons,towerDegree_cons,towerDegree_cons,ih,← mul_assoc]
      rfl
    rw [towerDegree_cons,towerDegree_cons,ih]

theorem degree_of_expansion (eq : expandSix xs = expandSix ys) :
    towerDegree xs = towerDegree ys := by rw [← expandSix_degree xs,eq,expandSix_degree]

theorem expandSix_order (xs : List (ℕ × ℕ)) :
    towerOrder (expandSix xs) = 2 ^ orderLoss xs * towerOrder xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = (4,2)
    · subst a
      rw [expandSix,ite_eq_left rfl,orderLoss,ite_eq_left rfl,multiply_order,multiply_order,
        multiply_order,towerDegree_cons,expandSix_degree,ih,pow_add,pow_mul]
      change (2 ^ 3) ^ towerDegree xs * (6 ^ towerDegree xs * (2 ^ orderLoss xs * towerOrder xs)) =
        2 ^ towerDegree xs * 2 ^ orderLoss xs * (24 ^ towerDegree xs * towerOrder xs)
      rw [← mul_assoc,← mul_pow,
        show (2:ℕ) ^ 3 * 6 = 2 * 24 by decide,mul_pow]
      ac_rfl
    rw [expandSix,ite_eq_right h,orderLoss,ite_eq_right h,multiply_order,multiply_order,
      expandSix_degree,ih]
    ac_rfl

theorem orderLoss_lt (valid : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1) :
    orderLoss xs < towerDegree xs := by
  induction xs with
  | nil => exact Nat.one_pos
  | cons a xs ih =>
    obtain ⟨⟨lo,hi⟩,tail⟩ := List.forall_mem_cons.mp valid
    have lt := ih tail
    have two : 2 ≤ a.1.choose a.2 := by
      have := subset_nontrivial lo
        (show 2*a.2 ≤ Fintype.card (Fin a.1) by rw [Fintype.card_fin]; exact hi)
      have v := Fintype.one_lt_card (α := Letters.Subsets (Fin a.1) a.2)
      rw [Fintype.card_finset_len,Fintype.card_fin] at v
      exact v
    rw [orderLoss,towerDegree_cons]
    have bound := Nat.mul_le_mul_right (towerDegree xs) two
    split <;> omega

end ThreePlane.Exchange.Wreath
