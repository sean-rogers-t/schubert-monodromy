module

public import ThreeGlobal.ExchangeRecoverOrder
public import ThreeGlobal.ExchangeTruncate

/-! Two orders of consecutive natural levels. -/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

variable {n L : ℕ}

def forwardLevels (n : ℕ) : List (ℕ × ℕ) := [(n,1),(n+1,1)]
def reverseLevels (n : ℕ) : List (ℕ × ℕ) := [(n+1,1),(n,1)]

theorem forward_valid (h : 2 ≤ n) :
    ∀ p ∈ forwardLevels n, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1 := by
  simp [forwardLevels]
  omega

theorem reverse_valid (h : 2 ≤ n) :
    ∀ p ∈ reverseLevels n, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1 := by
  simp [reverseLevels]
  omega

theorem swap_degrees (n : ℕ) : towerDegree (forwardLevels n) = n*(n+1) ∧
    towerDegree (reverseLevels n) = n*(n+1) := by
  simp [towerDegree,forwardLevels,reverseLevels,Nat.choose_one_right,Nat.mul_comm]

theorem swap_threshold :
    truncate L (forwardLevels n) = truncate L (reverseLevels n) ↔ L ≤ n := by
  simp [truncate,forwardLevels,reverseLevels]
  omega

private theorem factorial_small (h : 2 ≤ n) :
    n.factorial < (n+1)^(n-1) := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [Nat.factorial_succ]
    have e := Nat.mul_lt_mul_of_pos_left ih (Nat.succ_pos n)
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
    rw [Nat.add_sub_cancel]
    exact e.trans_le (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem swap_order (h : 2 ≤ n) :
    towerOrder (forwardLevels n) < towerOrder (reverseLevels n) := by
  have e := Nat.mul_lt_mul_of_pos_left (factorial_small h) (Nat.succ_pos n)
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
  simp only [towerOrder,forwardLevels,reverseLevels,towerDegree,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,Nat.choose_one_right,mul_one,pow_one]
  rw [Nat.factorial_succ,mul_pow,mul_assoc,← pow_succ,mul_comm ((n+1)^n)]
  exact Nat.mul_lt_mul_of_pos_left e (Nat.pow_pos (Nat.factorial_pos _))

end ThreePlane.Exchange.Wreath.Local
