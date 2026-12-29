module

public import ThreeGlobal.ExchangeComplexityMarkCut
public import ThreeGlobal.ExchangeComplexityMarkLow
public import ThreeGlobal.ExchangeComplexityMarkSum

/-!
# Lower bounds on every actual intersection

The two solutions meet a common space T specified by marked rows.
The minimum retains the case T = 0.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι K : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ}
    {z : VectorZ ι n}

open Module Matrix
variable [Fintype ι] {L : Type} [Field L]

variable [Field K] [Algebra K L] [CharZero K] {ar : ι → Arrows n L}

def markFloor (p : ι → Fin k → ℕ) (m : ℕ) (j : ι → Fin k) : ℤ :=
  let C := ∑ i, ((k:ℤ) - 1 - (j i).val)
  let V := ∑ i, (p i (j i) : ℤ)
  min (2*k - 2*C) (k - (m:ℤ) + V - C)

theorem common_bound (free : AlgebraicIndependent K (entries ar)) (b : ι → Fin (n+1))
    (pos : 0 < finrank L (commonSub ar b)) :
    (finrank L (commonSub ar b) : ℤ) + (∑ i, ((n:ℤ) - (b i).val)) ≤ n := by
  have h := Exchange.nonneg free (common_kept ar b)
  exact mark_top b rfl (common_ranks free b) h pos

theorem marks_force (s : Shape p n m) (q : Problem K ar (ranks (heights s) k))
    (X Y : Fiber ar (ranks (heights s) k)) (j : ι → Fin k) :
    markFloor p m j ≤ rk (X.val ⊓ Y.val) none := by
  let b := fun i => mark s i (j i)
  have low := pair_common s q X Y j
  rw [markFloor]
  by_cases zero : finrank L (commonSub ar b) = 0
  · change finrank L (commonSub ar (fun i => mark s i (j i))) = 0 at zero
    rw [zero] at low
    exact (min_le_left ..).trans (by omega)
  have hi := common_bound q.free b (Nat.pos_of_ne_zero zero)
  have term (i) : (n:ℤ) - (b i).val = ((k:ℤ) - 1 - (j i).val) + (p i (j i) : ℤ) := by
    have := s.bound i (j i)
    have := s.size
    dsimp only [b,mark,prescribedPivots]
    omega
  rw [Finset.sum_congr rfl (fun i _ => term i),Finset.sum_add_distrib] at hi
  have := s.size
  dsimp only [b] at hi
  exact (min_le_right ..).trans (by omega)

end ThreePlane.Compute.LR.Separation
