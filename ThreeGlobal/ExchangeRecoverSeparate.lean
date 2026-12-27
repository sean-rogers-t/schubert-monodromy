module

public import ThreeGlobal.ExchangeRecoverLoss
public import ThreeGlobal.ExchangeRecoverPacking

/-!
# The order separates all compressions of a given pair structure

At the first differing prefix one list pays the full outer degree
in the exponent, while the alternative and every remaining choice
together contribute strictly less than this degree.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Wreath

variable {xs ys : List (ℕ × ℕ)} {a : ℕ × ℕ}

private theorem mismatch (valid : ∀ k ∈ ys, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1)
    (eq : (2,1) :: (3,1) :: expandSix xs = a :: expandSix ys) :
    orderLoss ((4,2) :: xs) ≠ orderLoss (a :: ys) := by
  obtain ⟨rfl,rest⟩ := List.cons.inj eq
  obtain ⟨zs,rfl,h⟩ := Packings.peel (by simp) rest.symm
  have bound := orderLoss_lt (List.forall_mem_cons.mp valid).2
  rw [degree_of_expansion h] at bound
  simp only [orderLoss]
  split_ifs <;> first | contradiction | omega

theorem orderLoss_injective
    (u : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1)
    (v : ∀ k ∈ ys, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1)
    (eq : expandSix xs = expandSix ys) (loss : orderLoss xs = orderLoss ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => rw [expandSix,expandSix] at eq; split at eq <;> contradiction
  | cons a xs ih =>
    cases ys with
    | nil => rw [expandSix,expandSix] at eq; split at eq <;> contradiction
    | cons b ys =>
      have left := (List.forall_mem_cons.mp u).2
      have right := (List.forall_mem_cons.mp v).2
      rw [expandSix,expandSix] at eq
      by_cases h : a = (4,2) <;> by_cases k : b = (4,2)
      · rw [ite_eq_left h,ite_eq_left k] at eq
        have tail := (List.cons.inj (List.cons.inj eq).2).2
        rw [orderLoss,ite_eq_left h,orderLoss,ite_eq_left k,degree_of_expansion tail] at loss
        exact congr (congrArg List.cons (h.trans k.symm))
          (ih left right tail (Nat.add_left_cancel loss))
      · rw [ite_eq_left h,ite_eq_right k] at eq
        subst a
        exact (mismatch right eq loss).elim
      · rw [ite_eq_right h,ite_eq_left k] at eq
        subst b
        exact (mismatch left eq.symm loss.symm).elim
      rw [ite_eq_right h,ite_eq_right k] at eq
      rw [orderLoss,ite_eq_right h,orderLoss,ite_eq_right k] at loss
      obtain ⟨head,tail⟩ := List.cons.inj eq
      exact congr (congrArg List.cons head) (ih left right tail loss)

theorem order_separates
    (u : ∀ k ∈ xs, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1)
    (v : ∀ k ∈ ys, 1 ≤ k.2 ∧ 2*k.2 ≤ k.1)
    (eq : expandSix xs = expandSix ys) (order : towerOrder xs = towerOrder ys) : xs = ys := by
  have h := congrArg towerOrder eq
  rw [expandSix_order,expandSix_order,order] at h
  have power := Nat.mul_right_cancel (towerOrder_pos _) h
  exact orderLoss_injective u v eq (Nat.pow_right_injective (by decide : 2 ≤ 2) power)

end ThreePlane.Exchange.Wreath
