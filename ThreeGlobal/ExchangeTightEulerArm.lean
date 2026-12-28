module

public import ThreeGlobal.ExchangeTightEulerRows
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Evaluating the Euler contribution of two jump rows

The row indices p,q are zero-based. The last possible pair is (2,3),
so 5−p−q measures the total displacement towards earlier rows.
-/

@[expose] public section
namespace ThreePlane.Exchange.Wreath.Local.Tight

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Pair

variable {ι : Type} [Fintype ι] {n m : ℕ} {a : ι → Fin 4 → ℕ}
    {u : ℕ × (ι → Fin 4 → ℕ)} {p q : ι → Fin 4}

private theorem count_two (x y t : Fin (n+1)) :
    count ![x,y] t = (if x ≤ t then 1 else 0) + (if y ≤ t then 1 else 0) := by
  rw [count,Finset.card_filter,Fin.sum_univ_two]
  rfl

private theorem expanded (s : Shape a n m) (i : ι) (p q : Fin 4)
    (rows : ∀ r, u.2 i r = (if p ≤ r then 1 else 0) + (if q ≤ r then 1 else 0))
    (t : Fin (n+1)) :
    expandMarks s u (some (i,t)) = count ![mark s i p,mark s i q] t := by
  rw [count_two]
  simp only [expandMarks,← before_count (mark_strict s i)]
  split
  next hz => simp [hz]
  rw [rows]
  simp only [Fin.le_def]
  split_ifs <;> omega

private theorem at_mark (s : Shape a n m) (i : ι) (j : Fin 4) :
    expandMarks s u (some (i,mark s i j)) = u.2 i j := by
  simp only [expandMarks,count_mark (mark_strict s i),Nat.add_one_ne_zero,↓reduceDIte,
    Nat.add_sub_cancel,Fin.eta]

private theorem arm (s : Shape a n m) (Y : VectorZ ι n) (i : ι) (p q : Fin 4)
    (rows : ∀ r, u.2 i r = (if p ≤ r then 1 else 0) + (if q ≤ r then 1 else 0)) :
    armForm (fun t => asInt (expandMarks s u) (some (i,t)))
      (fun t => Y (some (i,t))) (Y none) =
    Y (some (i,mark s i p)) + Y (some (i,mark s i q)) - 2 * Y none := by
  simp only [asInt, expanded s i p q rows]
  rw [armForm_count,Fin.sum_univ_two]
  norm_num

private theorem marked_dim (s : Shape a n m) (i : ι) (j : Fin 4) :
    dims ι n (some (i,mark s i j)) - ranks (heights s) 4 (some (i,mark s i j)) =
      (m : ℤ) - a i j := by
  have := s.bound i j
  simp only [dims,armDim,ranks,armRank,heights,count_mark (mark_strict s i)]
  dsimp [mark,prescribedPivots]
  omega

private theorem exterior_at (s : Shape a n m) (i : ι) (j : Fin 4) :
    exterior (heights s) 4 (asInt (expandMarks s u)) (some (i,mark s i j)) =
      (m : ℤ) - a i j - (j.val + 1 : ℕ) + u.2 i j := by
  simp only [exterior,Pi.add_apply,Pi.sub_apply,marked_dim,asInt,at_mark]
  simp only [ranks,armRank,heights,count_mark (mark_strict s i)]

private theorem exterior_center (s : Shape a n m) (rank : u.1 = 2) :
    exterior (heights s) 4 (asInt (expandMarks s u)) none = (m : ℤ)-2 := by
  have := s.size
  change (n : ℤ) - ↑(4 : ℕ) - ↑(4 : ℕ) + u.1 = _
  omega

private theorem quotient_center (s : Shape a n m) :
    (dims ι n - ranks (heights s) 4) none = (m : ℤ) := by
  have := s.size
  change (n : ℤ) - ↑(4 : ℕ) = _
  omega

private theorem self_cost (s : Shape a n m) (rank : u.1 = 2) (i : ι)
    (p q : Fin 4) (lt : p < q)
    (rows : ∀ r, u.2 i r = (if p ≤ r then 1 else 0) + (if q ≤ r then 1 else 0)) :
    let Y := exterior (heights s) 4 (asInt (expandMarks s u))
    armForm (fun t => asInt (expandMarks s u) (some (i,t)))
      (fun t => Y (some (i,t))) (Y none) =
    ((5 - p.val - q.val : ℕ) : ℤ) - (a i p + a i q : ℕ) := by
  dsimp only
  rw [arm s _ i p q rows,exterior_at,exterior_at,exterior_center s rank,rows,rows]
  simp only [le_refl,lt.le,lt.not_ge,ite_true,ite_false]
  omega

private theorem mixed_cost (s : Shape a n m) (i : ι) (p q : Fin 4)
    (rows : ∀ r, u.2 i r = (if p ≤ r then 1 else 0) + (if q ≤ r then 1 else 0)) :
    let Y := dims ι n - ranks (heights s) 4
    armForm (fun t => asInt (expandMarks s u) (some (i,t)))
      (fun t => Y (some (i,t))) (Y none) = -((a i p + a i q : ℕ) : ℤ) := by
  dsimp only
  rw [arm s _ i p q rows,quotient_center,Pi.sub_apply,Pi.sub_apply,marked_dim,marked_dim]
  omega

theorem evaluate (s : Shape a n m) (rank : u.1 = 2) (lt : ∀ i, p i < q i)
    (rows : ∀ i r, u.2 i r = (if p i ≤ r then 1 else 0) + (if q i ≤ r then 1 else 0)) :
    let Z := asInt (expandMarks s u)
    let d := ∑ i, (5 - (p i).val - (q i).val)
    let c := ∑ i, (a i (p i) + a i (q i))
    euler Z (exterior (heights s) 4 Z) = 2 * ((m : ℤ)-2) + d - c ∧
    euler Z (dims ι n - ranks (heights s) 4) = 2 * (m : ℤ) - c := by
  have first : asInt (expandMarks s u) none = 2 := by
    change (u.1 : ℤ) = 2
    omega
  have self (i) := self_cost s rank i (p i) (q i) (lt i) (rows i)
  have mixed (i) := mixed_cost s i (p i) (q i) (rows i)
  dsimp only at self mixed ⊢
  constructor
  · rw [euler_arms,first]
    simp only [self,Finset.sum_sub_distrib,Nat.cast_sum]
    rw [exterior_center s rank,add_sub_assoc]
  rw [euler_arms,first]
  simp only [mixed,Finset.sum_neg_distrib,Nat.cast_sum]
  rw [quotient_center,sub_eq_add_neg]

end ThreePlane.Exchange.Wreath.Local.Tight
