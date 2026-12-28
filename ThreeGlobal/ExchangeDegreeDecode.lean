module

public import ThreeGlobal.ExchangeKnownDegree
public import ThreeGlobal.ExchangeWindowStop
public import Mathlib.Data.Nat.Sqrt

/-!
# Reading a truncated list at known degree

An unsaturated head is already exact. For a saturated head, if the tail
is exact, division gives the degree of the head. If the tail is also
saturated then both degrees are at least L. The absence of an unequal
factorization forces them to be equal, so an integer square root suffices.
Only singleton levels can be saturated, so their degrees give their
alphabet sizes directly.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local

variable {xs : List (ℕ × ℕ)} {d L N j : ℕ}

namespace Repair

private theorem square_lt_choose (lo : 3 ≤ j) (hi : 3*j ≤ N) :
    N*N < N.choose j := by
  induction j, lo using Nat.le_induction with
  | base =>
    have middle : N*3 < (N-1).choose 2 := by
      have bound := Nat.mul_le_mul_left (N-1) (show 7 ≤ N-1-1 by omega)
      rw [← Nat.two_mul_choose_two] at bound
      omega
    have eq := Nat.add_one_mul_choose_eq (N-1) 2
    rw [show N-1+1 = N by omega] at eq
    have cmp := Nat.mul_lt_mul_of_pos_left middle (show 0 < N by omega)
    rw [eq,← Nat.mul_assoc] at cmp
    exact Nat.lt_of_mul_lt_mul_right cmp
  | succ j _ ih =>
    exact (ih (by omega)).trans_le (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem split_two (big : 3 ≤ L) (many : L*2 ≤ N) :
    ∃ A B, L ≤ A ∧ A < B ∧ N.choose 2 = A*B := by
  by_cases even : N%2 = 0
  · refine ⟨N/2,N-1,by omega,by omega,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [Nat.two_mul_choose_two,← Nat.mul_assoc,show 2*(N/2) = N by omega]
  refine ⟨(N-1)/2,N,by omega,by omega,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Nat.two_mul_choose_two,← Nat.mul_assoc,show 2*((N-1)/2) = N-1 by omega,Nat.mul_comm]

/-- Every saturated level with subset size at least two would itself
produce a forbidden factorization. For j ≥ 3 split the divisor N across
the product of the binomial and j. The part dividing the binomial is at
least N/j and at most N, strictly below the complementary factor. -/
theorem split_binomial (lo : 2 ≤ j) (big : 3 ≤ L) (many : L*j ≤ N) :
    ∃ A B, L ≤ A ∧ A < B ∧ N.choose j = A*B := by
  rcases lo.eq_or_lt with rfl|large
  · exact split_two big many
  have hi := (Nat.mul_le_mul_right j big).trans many
  have pos : 0 < N := by omega
  have dvd : N ∣ N.choose j * j := by
    have h := Nat.add_one_mul_choose_eq (N-1) (j-1)
    rw [show N-1+1 = N by omega,show j-1+1 = j by omega] at h
    exact ⟨_,h.symm⟩
  obtain ⟨A,C,ha,hc,eq⟩ := Nat.dvd_mul.mp dvd
  have small := Nat.le_of_dvd (show 0 < j by omega) hc
  have lower := Nat.le_of_mul_le_mul_right
    (many.trans (eq.symm.le.trans (Nat.mul_le_mul_left A small))) (show 0 < j by omega)
  have upper : A ≤ N := Nat.le_of_dvd pos ⟨C,eq.symm⟩
  obtain ⟨B,hB⟩ := ha
  refine ⟨A,B,lower,?_,hB⟩
  exact Nat.lt_of_mul_lt_mul_left
    ((Nat.mul_le_mul upper upper).trans_lt ((square_lt_choose large hi).trans_eq hB))

/-- At sufficient arity only natural symmetric levels can be capped. -/
theorem saturated_singleton (lo : 1 ≤ j) (big : 3 ≤ L) (many : L*j ≤ N)
    (pos : 0 < d) (closed : ¬ ∃ A B, L ≤ A ∧ A < B ∧ N.choose j * d = A*B) : j = 1 := by
  by_contra ne
  obtain ⟨A,B,hA,lt,eq⟩ := split_binomial (by omega : 2 ≤ j) big many
  exact closed ⟨A,B*d,hA,lt.trans_le (Nat.le_mul_of_pos_right _ pos),
    by rw [eq,Nat.mul_assoc]⟩

def headDegree (d L : ℕ) (tail : List (ℕ × ℕ)) : ℕ :=
  if uncapped L tail then d / towerDegree tail else Nat.sqrt d

private theorem headDegree_eq {a : ℕ} (v : ∀ p ∈ xs, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1)
    (ha : L ≤ a) (closed : ¬ ∃ A B, L ≤ A ∧ A < B ∧ a * towerDegree xs = A*B) :
    headDegree (a * towerDegree xs) L (truncate L xs) = a := by
  rw [headDegree]
  split
  next done =>
    rw [truncate_exact v ((uncapped_truncate_iff v L).mp done),Nat.mul_comm,
      Nat.mul_div_cancel_left _ (degree_bounds v).1]
  next more =>
    obtain ⟨p,hp,large⟩ := (lt_neededArity_iff v L).mp
      (lt_of_not_ge (mt (uncapped_truncate_iff v L).mpr more))
    have hb := (Nat.le_mul_of_pos_right L (v p hp).1).trans
      (large.trans ((degree_bounds v).2 p hp))
    have same : a = towerDegree xs := le_antisymm
      (le_of_not_gt fun lt => closed ⟨_,_,hb,lt,Nat.mul_comm _ _⟩)
      (le_of_not_gt fun lt => closed ⟨_,_,ha,lt,rfl⟩)
    rw [← same,Nat.sqrt_eq]

def headSize (d L c j : ℕ) (tail : List (ℕ × ℕ)) : ℕ :=
  if c < L*j then c else headDegree d L tail

private theorem headSize_eq (v : ∀ p ∈ xs, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1)
    (lo : 1 ≤ j) (big : 3 ≤ L)
    (closed : ¬ ∃ A B, L ≤ A ∧ A < B ∧ N.choose j * towerDegree xs = A*B) :
    headSize (N.choose j * towerDegree xs) L (min N (L*j)) j (truncate L xs) = N := by
  rw [headSize]
  split
  · omega
  have large : L*j ≤ N := by omega
  obtain rfl := saturated_singleton lo big large (degree_bounds v).1 closed
  rw [Nat.choose_one_right] at closed ⊢
  rw [Nat.mul_one] at large
  exact headDegree_eq v large closed

end Repair

/-- Restore the alphabet sizes from the degree and a truncated list.
The correctness statement assumes that the data come from a valid list. -/
def repair (d L : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (c,j)::tail =>
    let n := Repair.headSize d L c j tail
    (n,j) :: repair (d / n.choose j) L tail

theorem repair_eq (valid : ∀ p ∈ xs, 1 ≤ p.2 ∧ 2*p.2 ≤ p.1)
    (deg : towerDegree xs = d) (big : 3 ≤ L)
    (closed : ¬ ∃ A B, L ≤ A ∧ A < B ∧ d = A*B) :
    repair d L (truncate L xs) = xs := by
  subst d
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨N,j⟩ := a
    obtain ⟨⟨lo,hi⟩,v⟩ := List.forall_mem_cons.mp valid
    change 1 ≤ j at lo
    change 2*j ≤ N at hi
    have pos : 0 < N.choose j := Nat.choose_pos (by omega)
    have tail : ¬ ∃ A B, L ≤ A ∧ A < B ∧ towerDegree xs = A*B := by
      rintro ⟨A,B,hA,lt,eq⟩
      apply closed
      refine ⟨A,N.choose j * B,hA,lt.trans_le (Nat.le_mul_of_pos_left _ pos),?_⟩
      change N.choose j * towerDegree xs = _
      rw [eq,Nat.mul_left_comm]
    change repair (N.choose j * towerDegree xs) L ((min N (L*j),j)::truncate L xs) = _
    rw [repair]
    dsimp only
    rw [Repair.headSize_eq (N := N) v lo big closed,Nat.mul_div_cancel_left _ pos,ih v tail]

end ThreePlane.Exchange.Wreath.Local