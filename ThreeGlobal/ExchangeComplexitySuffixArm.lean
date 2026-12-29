module

public import ThreeGlobal.ExchangeComplexitySuffixBill

/-!
# The menu on a width-two rectangle

At meeting center two, take just the final two jumps on an arm with
shape (2^{K−3}). We verify the actual path generator and both arm filters
before identifying the compressed partitions.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas.Suffix

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Algorithm

variable {ι : Type} {K m : ℕ} {r : VectorZ ι (K+m)} {i : ι}

/-- The full ordinary rank along the arm of shape (2^{K−3}). -/
def wall (K m j : ℕ) : ℤ :=
  max (max 0 (min ((K : ℤ) - 3) ((j : ℤ) - m + 2))) ((j : ℤ) - m)

/-- Choose the two jumps at K+m−1 and K+m. -/
def lastTwo (K m : ℕ) : DP.Arm (K+m) :=
  fun j => max 0 ((j.val : ℤ) - K - m + 2)

theorem lastTwo_end (hk : 4 ≤ K) :
    lastTwo K m (Fin.last (K+m)) = 2 ∧ wall K m (K+m) = K := by
  simp only [lastTwo,Fin.val_last,wall]
  omega

theorem wall_bounds (hk : 4 ≤ K) (wide : K ≤ m) (j : Fin (K+m+1)) :
    0 ≤ lastTwo K m j ∧ lastTwo K m j ≤ wall K m j.val ∧
    wall K m j.val + wall K m j.val ≤ j.val := by
  unfold lastTwo wall
  omega

theorem wall_next (hk : 4 ≤ K) (j : Fin (K+m)) :
    lastTwo K m j.castSucc ≤ lastTwo K m j.succ ∧
    lastTwo K m j.succ - lastTwo K m j.castSucc ≤
      wall K m j.succ.val - wall K m j.castSucc.val := by
  simp only [lastTwo,wall,Fin.val_castSucc,Fin.val_succ]
  omega

theorem generated (center : r none = K) (hk : 4 ≤ K) (wide : K ≤ m)
    (shape : ∀ j, r (some (i,j)) = wall K m j.val) :
    lastTwo K m ∈ Choices.meet r 2 i := by
  apply Choices.mem_assignments
  intro j
  cases j using Fin.lastCases with
  | last =>
    rw [Choices.next_last,Choices.Rule.allows_iff]
    simp only [Choices.arrow,Fin.lastCases_last,Choices.meetRule,Joint.Fast.meetMin,
      armSource,armTarget,dims,armDim,shape,center,Fin.val_last,
      (lastTwo_end hk).1,(lastTwo_end hk).2]
    omega
  | cast j =>
    rw [Choices.next_cast,Choices.Rule.allows_iff]
    simp only [Choices.arrow,Fin.lastCases_castSucc,Choices.meetRule,Joint.Fast.meetMin,
      armSource,armTarget,dims,armDim,shape]
    have u := wall_bounds hk wide j.castSucc
    have v := wall_next hk j
    omega

theorem accepted (center : r none = K) (hk : 4 ≤ K) (wide : K ≤ m)
    (shape : ∀ j, r (some (i,j)) = wall K m j.val) :
    (DP.meetings r).first.valid 2 i (lastTwo K m) ∧
    (DP.meetings r).second.valid 2 i (lastTwo K m) := by
  constructor
  · constructor
    · intro j
      exact ⟨(wall_bounds hk wide j).1,(wall_bounds hk wide j).2.1.trans_eq (shape j).symm⟩
    rintro (_|j)
    · exact (lastTwo_end hk).1.le
    exact (wall_next hk j).1
  constructor
  · intro j
    simp only [DP.meetings,DP.column,DP.applyAt,DP.paste,Pi.sub_apply,dims,armDim,shape]
    have := wall_bounds hk wide j
    omega
  rintro (_|j)
  · simp only [DP.meetings,DP.column,DP.applyAt,DP.paste,armSource,armTarget,
      shape,center,Fin.val_last,(lastTwo_end hk).1,(lastTwo_end hk).2]
    exact le_rfl
  simp only [DP.meetings,DP.column,DP.applyAt,DP.paste,armSource,armTarget,shape]
  have := wall_next hk j
  omega

end ThreePlane.Compute.LR.Product.Atlas.Suffix
