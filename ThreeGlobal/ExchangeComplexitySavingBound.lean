module

public import ThreeGlobal.ExchangeComplexitySavingJumps

/-!
# Charge distinct jumps jointly

A jump at prescribed row r contributes p(r)+r to the variable part
of the discount. Taking the largest a such values enforces that no
row contributes twice. The threshold formula avoids subset enumeration.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation.Saving

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ} {z : VectorZ ι n}

/-- Each original row has a nonnegative weight, with zero-based indices. -/
def weight (v : Fin k → ℕ) (r : Fin k) := v r + r.val

def thresholds (v : Fin k → ℕ) := insert 0 (Finset.univ.image (weight v))

def price (v : Fin k → ℕ) (a t : ℕ) := a*t + ∑ r, (weight v r - t)

def cap (v : Fin k → ℕ) (a : ℕ) :=
  (thresholds v).inf' ⟨0,Finset.mem_insert_self ..⟩ (price v a)

theorem cap_le (v : Fin k → ℕ) (a t : ℕ) (h : t ∈ thresholds v) :
    cap v a ≤ price v a t := Finset.inf'_le _ h

theorem distinct_le (v : Fin k → ℕ) (f : Fin a ↪ Fin k) :
    (∑ j, weight v (f j)) ≤ cap v a := by
  apply Finset.le_inf'
  intro t _
  have unique : (∑ j, (weight v (f j) - t)) ≤ ∑ r, (weight v r - t) := by
    have le := Finset.sum_le_sum_of_subset
      (f := fun r => weight v r - t) (Finset.subset_univ (Finset.univ.image f))
    rwa [Finset.sum_image (fun _ _ _ _ e => f.injective e)] at le
  apply le_trans _ (Nat.add_le_add_left unique (a*t))
  have e : a*t = ∑ _ : Fin a, t := by simp
  rw [e,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => by omega

def offset (k a : ℕ) := ∑ j : Fin a, (k-a+j.val)

def discount (v : Fin k → ℕ) (a : ℕ) := cap v a - offset k a

variable [Fintype ι]

def total (p : ι → Fin k → ℕ) (a : ℕ) := ∑ i, discount (p i) a

theorem arm_saving (s : Shape p n m)
    (left : Inside.Valid (ranks (heights s) k) z)
    (right : Inside.Increasing (ranks (heights s) k - z))
    (cen : z none = a) (i : ι) :
    let r := ranks (heights s) k
    let c := dims ι n - (r+r-z)
    (-(discount (p i) a : ℤ)) ≤
      armForm (fun t => z (some (i,t))) (fun t => c (some (i,t))) (c none) := by
  intro r c
  have le : a ≤ k := by
    have h : z none ≤ k := (left.1 none).2
    omega
  have center : c none = (m : ℤ) - k + a := by
    change (n : ℤ) - ((k : ℤ) + k - z none) = _
    have := s.size
    omega
  obtain ⟨f,hit,h⟩ := jumps s left right cen i
  have each (j : Fin a) : c (some (i,mark s i (f j))) - c none =
      ((k-a+j.val : ℕ) : ℤ) - (weight (p i) (f j) : ℤ) := by
    rw [center]
    change ((mark s i (f j)).val : ℤ) - ((heights s i (mark s i (f j)) : ℤ) +
      heights s i (mark s i (f j)) - z (some (i,mark s i (f j)))) - _ = _
    rw [hit,heights,count_mark (mark_strict s i)]
    have := s.bound i (f j)
    dsimp only [mark,prescribedPivots,weight]
    omega
  have eq : (∑ j, c (some (i,mark s i (f j)))) - (a : ℤ) * c none =
      (offset k a : ℤ) - ((∑ j, weight (p i) (f j) : ℕ) : ℤ) := by
    simpa only [offset,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_sum] using
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => each j)
  rw [h,armForm_count]
  rw [eq]
  have := distinct_le (p i) f
  unfold discount
  omega

theorem euler_saving (s : Shape p n m)
    (left : Inside.Valid (ranks (heights s) k) z)
    (right : Inside.Increasing (ranks (heights s) k - z)) (cen : z none = a) :
    (a : ℤ) * ((m : ℤ) - k + a) - total p a ≤
      euler z (dims ι n - (ranks (heights s) k + ranks (heights s) k - z)) := by
  let r := ranks (heights s) k
  let c := dims ι n - (r+r-z)
  have center : c none = (m : ℤ) - k + a := by
    change (n : ℤ) - ((k : ℤ) + k - z none) = _
    have := s.size
    omega
  change _ ≤ euler z c
  rw [euler_arms,cen,← center,total,Nat.cast_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
  exact add_le_add_right (Finset.sum_le_sum fun i _ => arm_saving s left right cen i) _

end ThreePlane.Compute.LR.Separation.Saving
