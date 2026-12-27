module

public import ThreeGlobal.ExchangeRecover
public import Mathlib.Data.Nat.Choose.Factorization

/-!
# Computing the degree and the two-adic valuation of a tower order

The executable calculation uses the binary digit sum formula for the
valuation of a factorial and successive exact divisions for binomial
coefficients. Neither the factorials nor the image orders are formed.
-/

@[expose] public section

namespace ThreePlane.Exchange.Wreath

namespace Compression

def factorialTwos (n : ℕ) := n - (Nat.digits 2 n).sum

theorem factorialTwos_eq (n : ℕ) :
    factorialTwos n = n.factorial.factorization 2 := by
  simpa [factorialTwos] using
    (Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two).symm

def chooseLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k+1, i, acc => chooseLoop n k (i+1) (acc * (n-i) / (i+1))

theorem chooseLoop_eq (n k i : ℕ) :
    chooseLoop n k i (n.choose i) = n.choose (i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [chooseLoop,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos _),
      ih,show i+1+k = i+(k+1) by omega]

def levelSize (a : ℕ × ℕ) := chooseLoop a.1 a.2 0 1

theorem levelSize_eq (a : ℕ × ℕ) : levelSize a = a.1.choose a.2 := by
  simpa [levelSize] using chooseLoop_eq a.1 a.2 0

theorem twos_cons (a : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    (towerOrder (a :: xs)).factorization 2 =
      towerDegree xs * a.1.factorial.factorization 2 + (towerOrder xs).factorization 2 := by
  rw [multiply_order,Nat.factorization_mul (pow_ne_zero _ (Nat.factorial_ne_zero _))
    (towerOrder_pos _).ne',Nat.factorization_pow,add_apply,
    smul_apply,smul_eq_mul]

theorem twos_expand (xs : List (ℕ × ℕ)) :
    (towerOrder (expandSix xs)).factorization 2 =
      orderLoss xs + (towerOrder xs).factorization 2 := by
  rw [expandSix_order,Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))
    (towerOrder_pos _).ne',Nat.factorization_pow,add_apply,
    smul_apply,smul_eq_mul,Nat.prime_two.factorization_self,mul_one]

/-- Moving out one layer repeats the entire inner action once per new point. -/
def statsAux : List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], d, w => (d,w)
  | a :: xs, d, w =>
    let c := levelSize a
    statsAux xs (d*c) (w*c + factorialTwos a.1)

theorem statsAux_eq (xs : List (ℕ × ℕ)) (d w : ℕ) :
    statsAux xs d w =
      (d*towerDegree xs,w*towerDegree xs + (towerOrder xs).factorization 2) := by
  induction xs generalizing d w with
  | nil =>
    change (d,w) = (d*1,w*1 + Nat.factorization 1 2)
    simp
  | cons a xs ih =>
    rw [statsAux,ih,levelSize_eq,factorialTwos_eq,towerDegree_cons,twos_cons,
      Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.add_assoc,
      Nat.mul_comm (a.1.factorial.factorization 2)]

end Compression

/-- Degree and valuation of the image order at two, in one pass. -/
def towerStats (xs : List (ℕ × ℕ)) := Compression.statsAux xs 1 0

theorem towerStats_eq (xs : List (ℕ × ℕ)) :
    towerStats xs = (towerDegree xs,(towerOrder xs).factorization 2) := by
  simp [towerStats,Compression.statsAux_eq]

def towerTwos (xs : List (ℕ × ℕ)) := (towerStats xs).2

theorem towerTwos_eq (xs : List (ℕ × ℕ)) :
    towerTwos xs = (towerOrder xs).factorization 2 := by
  rw [towerTwos,towerStats_eq]

end ThreePlane.Exchange.Wreath
