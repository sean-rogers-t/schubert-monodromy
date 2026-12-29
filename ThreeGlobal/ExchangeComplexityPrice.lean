module

public import ThreeGlobal.ExchangeComplexityPrefix
public import ThreeGlobal.ExchangeLRJointFastTests

/-!
# Pricing the shared left rectangle

The left subproblem has nonnegative Euler form. Subtract any nonnegative
multiple of that inequality from the meeting equality before optimizing
the rows. Integral pairs (u,v) allow fractional prices v/u.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι K : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ}
    {z : VectorZ ι n}

namespace Saving

def weighted (u v : ℕ) (w : Fin k → ℕ) (j : Fin k) :=
  u * w j + (u+v-1) * j.val

def rebateAt (u v : ℕ) (w : Fin k → ℕ) (a : ℕ) : ℤ :=
  (cap (weighted u v w) a : ℤ) - ((u:ℤ)+v) * offset k a

theorem read_rebate (u v : ℕ) (w : Fin k → ℕ) (ha : a ≤ k) :
    rebateAt u v w a =
      (((ordered (weighted u v w)).take a).sum : ℕ) - ((u:ℤ)+v) * offset k a := by
  rw [rebateAt,cap_eq _ ha]

variable [Fintype ι] {u v : ℕ}

def admissible (u v : ℕ) (p : ι → Fin k → ℕ) (m a : ℕ) : Prop :=
  (u : ℤ) * (a * ((m:ℤ)-k+a)) ≤
    (∑ i, rebateAt u v (p i) a) + (v:ℤ) * (a * ((k:ℤ)-a))

instance (u v : ℕ) (p : ι → Fin k → ℕ) (m a : ℕ) : Decidable (admissible u v p m a) := by
  unfold admissible
  infer_instance

theorem arm_price (s : Shape p n m)
    (left : Inside.Valid (ranks (heights s) k) z)
    (right : Inside.Increasing (ranks (heights s) k - z))
    (cen : z none = a) (i : ι) (pos : 0 < u+v) :
    let r := ranks (heights s) k
    let c := dims ι n - (r+r-z)
    let l := r-z
    (-(rebateAt u v (p i) a)) ≤
      u * armForm (fun t => z (some (i,t))) (fun t => c (some (i,t))) (c none) -
      v * armForm (fun t => z (some (i,t))) (fun t => l (some (i,t))) (l none) := by
  intro r c l
  have le : a ≤ k := by
    have h : z none ≤ k := (left.1 none).2
    omega
  have center : c none = (m : ℤ) - k + a := by
    change (n : ℤ) - ((k : ℤ) + k - z none) = _
    have := s.size
    omega
  have side : l none = (k : ℤ) - a := by change (k:ℤ)-z none = _; rw [cen]
  obtain ⟨f,hit,h⟩ := jumps s left right cen i
  let T (j) := some (i,mark s i (f j))
  have each (j : Fin a) :
      (u:ℤ) * (c (T j) - c none) - (v:ℤ) * (l (T j) - l none) =
        ((u:ℤ)+v) * ((k-a+j.val : ℕ) : ℤ) -
          (weight (weighted u v (p i)) (f j) : ℤ) := by
    have first : c (T j) - c none =
        ((k-a+j.val : ℕ) : ℤ) - (weight (p i) (f j) : ℤ) := by
      rw [center]
      change ((mark s i (f j)).val : ℤ) - ((heights s i (mark s i (f j)) : ℤ) +
        heights s i (mark s i (f j)) - z (some (i,mark s i (f j)))) - _ = _
      rw [hit,heights,count_mark (mark_strict s i)]
      have := s.bound i (f j)
      dsimp only [mark,prescribedPivots,weight]
      omega
    have second : l (T j) - l none =
        ((f j).val : ℤ) - ((k-a+j.val : ℕ) : ℤ) := by
      rw [side]
      change (heights s i (mark s i (f j)) : ℤ) - z (some (i,mark s i (f j))) - _ = _
      rw [hit,heights,count_mark (mark_strict s i)]
      omega
    rw [first,second]
    simp only [weight,weighted,Nat.cast_add,Nat.cast_mul,Nat.cast_sub pos,Nat.cast_one]
    ring
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => each j)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,T] at eq
  rw [h,armForm_count,armForm_count,eq]
  have b := distinct_le (weighted u v (p i)) f
  unfold rebateAt offset
  rw [Nat.cast_sum]
  have bb := Int.ofNat_le.mpr b
  rw [Nat.cast_sum] at bb
  omega

theorem paid (s : Shape p n m)
    (left : Inside.Valid (ranks (heights s) k) z)
    (right : Inside.Increasing (ranks (heights s) k - z)) (cen : z none = a)
    (meet : Joint.Fast.meetEuler (ranks (heights s) k) z) (pos : 0 < u+v) :
    admissible u v p m a := by
  let r := ranks (heights s) k
  let c := dims ι n - (r+r-z)
  let l := r-z
  have center : c none = (m : ℤ) - k + a := by
    change (n : ℤ) - ((k : ℤ) + k - z none) = _
    have := s.size
    omega
  have side : l none = (k : ℤ) - a := by change (k:ℤ)-z none = _; rw [cen]
  have one : euler z c = 0 := meet.1
  have two : 0 ≤ euler z l := meet.2.1
  have eq := congrArg (fun x : ℤ => (u:ℤ)*x) one
  have le := mul_nonneg (show (0:ℤ) ≤ v by omega) two
  rw [euler_arms,cen,center,mul_add] at eq
  rw [euler_arms,cen,side,mul_add] at le
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => arm_price s left right cen i pos
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_neg_distrib] at b
  change -(∑ i, rebateAt u v (p i) a) ≤
    u * (∑ i, armForm (fun t => z (some (i,t))) (fun t => c (some (i,t))) (c none)) -
    v * (∑ i, armForm (fun t => z (some (i,t))) (fun t => l (some (i,t))) (l none)) at b
  rw [center,side] at b
  unfold admissible
  linarith only [eq,le,b]

end Saving
end ThreePlane.Compute.LR.Separation
