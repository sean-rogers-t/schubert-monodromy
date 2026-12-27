module

public import ThreeGlobal.ExchangeUnorderedRead

import Mathlib.Tactic.Ring

@[expose] public section

namespace ThreePlane.Exchange.Wreath.Unordered

open Multiset

theorem proposal_count (cs : List ℕ) : (proposals cs).length = 4*cs.length := by
  simp [proposals,List.length_flatMap,Nat.mul_comm]

theorem shrinks {cs : List ℕ} {a b : ℕ} (h : pick cs = some (a,b)) :
    (divide cs ((a+b).choose a)).length + a = cs.length ∧ 1 ≤ a := by
  have e := List.find?_some h
  simp only [eligible,decide_eq_true_eq] at e
  have eq := Multiset.filter_add_not (· < (a+b).choose a) (↑cs : Multiset ℕ)
  rw [e.2.2.2.1] at eq
  have len := congrArg card eq
  rw [card_add,whole_card,Multiset.filter_coe,coe_card,coe_card] at len
  rw [divide,List.length_map,Nat.add_comm]
  exact ⟨len,e.1⟩

/-- Number of proposals allocated by peeling. An upper bound on successful
or unsuccessful eligibility checks. Arithmetic costs are separate. -/
def proposalsUsed : ℕ → List ℕ → ℕ
  | 0,_ => 0
  | r+1,cs =>
    (proposals cs).length + match pick cs with
    | none => 0
    | some (a,b) => proposalsUsed r (divide cs ((a+b).choose a))

theorem proposals_bound (cs : List ℕ) (r : ℕ) :
    proposalsUsed r cs ≤ 2*cs.length*(cs.length+1) := by
  induction r generalizing cs with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [proposalsUsed,proposal_count]
    cases e : pick cs with
    | none =>
      dsimp
      cases hl : cs.length with
      | zero => decide
      | succ n =>
        rw [show 2*(n+1)*(n+1+1)=4*(n+1)+2*n*(n+1) by ring]
        omega
    | some k =>
      obtain ⟨a,b⟩ := k
      let D := divide cs ((a+b).choose a)
      have small : D.length+1 ≤ cs.length := by
        obtain ⟨l,h⟩ := shrinks e
        unfold D
        omega
      have bound := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show D.length ≤ cs.length-1 by omega)) small
      have p := (ih D).trans bound
      have eq : 4*cs.length+2*(cs.length-1)*cs.length = 2*cs.length*(cs.length+1) := by
        obtain ⟨l,h⟩ := Nat.exists_eq_succ_of_ne_zero (show cs.length ≠ 0 by omega)
        rw [h,Nat.succ_sub_one,Nat.succ_eq_add_one]
        ring
      exact (Nat.add_le_add_left p _).trans_eq eq

end ThreePlane.Exchange.Wreath.Unordered
