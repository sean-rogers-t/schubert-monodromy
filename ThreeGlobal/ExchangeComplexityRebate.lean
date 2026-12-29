module

public import ThreeGlobal.ExchangeComplexityWidth

/-!
# Charge the intersection one row at a time

At a proposed intersection of dimension a and distance δ = k−a,
a jump in row j can be shifted at most δ positions. The displacement
uses up part of the available discount. Keep that information instead
of using the same width at every jump.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι K : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ}
    {z : VectorZ ι n}

/-- Row indices are zero based. -/
def rebate (v : Fin k → ℕ) (a : ℕ) (j : Fin a) :=
  Finset.univ.sup fun i : Fin k =>
    if j.val ≤ i.val then v i - (k-a+j.val-i.val) else 0

def pulse (u : Fin (n+1) → ℤ) (j : Fin a) (t : Fin (n+1)) : ℤ :=
  if (j.val : ℤ) < u t then 1 else 0

theorem pulsed (u : Fin (n+1) → ℤ) (t : Fin (n+1)) (b : 0 ≤ u t ∧ u t ≤ a) :
    ∑ j : Fin a, pulse u j t = u t := by
  rw [show (fun j : Fin a => pulse u j t) =
    (fun j : Fin a => if j.val < (u t).toNat then (1:ℤ) else 0) by
      funext j; unfold pulse; split <;> split <;> omega]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  by_cases all : (u t).toNat = a
  · rw [all,Finset.filter_true_of_mem (fun j _ => j.isLt),Finset.card_univ,Fintype.card_fin]
    omega
  let i : Fin a := ⟨(u t).toNat,by omega⟩
  have h : (Finset.univ.filter fun j : Fin a => j.val < (u t).toNat) = Finset.Iio i := by
    ext j
    rw [Finset.mem_filter,and_iff_right (Finset.mem_univ _),Finset.mem_Iio]
    rfl
  rw [h,Fin.card_Iio]
  exact Int.toNat_of_nonneg b.1

theorem pulse_sum (u v : Fin (n+1) → ℤ) (c : ℤ) (b : ∀ t, 0 ≤ u t ∧ u t ≤ a) :
    armForm u v c = ∑ j : Fin a, armForm (pulse u j) v c := by
  have e (t : Fin (n+1)) (d : ℤ) : u t * d = ∑ j : Fin a, pulse u j t * d := by
    rw [← Finset.sum_mul,pulsed u t (b t)]
  simp only [armForm,e,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin (n+1))),
    Finset.sum_comm (s := Finset.univ (α := Fin n))]
theorem level_cost [Fintype ι] (s : Shape p n m)
    (left : Inside.Valid (ranks (heights s) k) z)
    (right : Inside.Increasing (ranks (heights s) k - z))
    (cen : z none = a) (i : ι) (t : Fin (n+1)) (j' : Fin a) (pos : (j'.val : ℤ) < z (some (i,t))) :
    (m : ℤ) - k + a - rebate (p i) a j' ≤
      (t.val : ℤ) - (heights s i t + (heights s i t : ℤ) - z (some (i,t))) := by
  have zt : z (some (i,t)) ≤ heights s i t := (left.1 _).2
  have ht : 0 < heights s i t := by omega
  have le : heights s i t ≤ k := count_le _ _
  let j : Fin k := ⟨heights s i t - 1,by omega⟩
  have hj : j.val + 1 = heights s i t := Nat.sub_add_cancel ht
  have h := (before_count (mark_strict s i) j t).mp
    (show j.val < heights s i t by omega)
  change (mark s i j).val ≤ t.val at h
  dsimp only [mark,prescribedPivots] at h
  have cap : (heights s i t : ℤ) - z (some (i,t)) ≤ (k : ℤ) - z none :=
    right.center i t
  have pick : p i j - (k-a+j'.val-j.val) ≤ rebate (p i) a j' := by
    apply le_trans _ (Finset.le_sup (f := fun q : Fin k =>
      if j'.val ≤ q.val then p i q - (k-a+j'.val-q.val) else 0) (Finset.mem_univ j))
    rw [ite_eq_left (by omega)]
  omega


variable [Fintype ι]

def saving (p : ι → Fin k → ℕ) (a : ℕ) := ∑ i, ∑ j, rebate (p i) a j

theorem euler_saving (s : Shape p n m)
    (left : Inside.Valid (ranks (heights s) k) z)
    (right : Inside.Increasing (ranks (heights s) k - z)) (cen : z none = a) :
    (a : ℤ) * ((m : ℤ) - k + a) - saving p a ≤
      euler z (dims ι n - (ranks (heights s) k + ranks (heights s) k - z)) := by
  let r := ranks (heights s) k
  let c := dims ι n - (r+r-z)
  have center : c none = (m : ℤ) - k + a := by
    change (n : ℤ) - ((k : ℤ) + k - z none) = _
    have := s.size
    omega
  have each (i : ι) : -(↑(∑ j, rebate (p i) a j) : ℤ) ≤
      armForm (fun t => z (some (i,t))) (fun t => c (some (i,t))) (c none) := by
    rw [pulse_sum (a := a) _ _ _ (fun t =>
      ⟨(left.1 _).1, (left.2.center i t).trans_eq cen⟩),Nat.cast_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [← one_mul (↑(rebate (p i) a j) : ℤ)]
    apply arm_bound _ _ _ _ _ (by intro t; unfold pulse; split <;> omega)
      (by
        intro t
        have h : z (some (i,t.castSucc)) ≤ z (some (i,t.succ)) := left.2 (i,some t)
        unfold pulse
        dsimp only
        split <;> split <;> omega)
      (by unfold pulse; split <;> omega) (Int.natCast_nonneg _)
    intro t pos
    rw [center]
    apply level_cost s left right cen i t j
    unfold pulse at pos
    split at pos
    · assumption
    omega
  change _ ≤ euler z c
  rw [euler_arms,cen,← center,saving,Nat.cast_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
  exact add_le_add_right (Finset.sum_le_sum fun i _ => each i) _

end ThreePlane.Compute.LR.Separation
