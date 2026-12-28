module

public import ThreeGlobal.ExchangeLRDPBoundCutWork

/-!
# Summing over central dimensions

The capped upper search has quotient height at most the original
central rank. A single application of Vandermonde bounds the sum
of the numbers of accumulator shapes over all those heights by
`n.choose R`, where `R` is the original central rank. The same sum
bounds the pair of shapes in the meeting search.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open Product ThreePlane.Exchange.Algorithm

variable {ι : Type} {n : ℕ} {r : VectorZ ι n} {z : ℤ}

def downTrials (r : VectorZ ι n) : Finset ℤ := Finset.Icc 0 (r none)

def upTrials (r : VectorZ ι n) : Finset ℤ := Finset.Icc (r none) (n : ℤ)

def capTrials (r : VectorZ ι n) : Finset ℤ := Finset.Icc (r none) (min (n : ℤ) (2*r none))

theorem down_bounds (h : z ∈ downTrials r) : 0 ≤ z ∧ z ≤ r none := Finset.mem_Icc.mp h

theorem up_bounds (h : z ∈ upTrials r) : r none ≤ z ∧ z ≤ n := Finset.mem_Icc.mp h

theorem cap_bounds (h : z ∈ capTrials r) : (r none ≤ z ∧ z ≤ n) ∧ z ≤ 2*r none := by
  obtain ⟨x,y⟩ := Finset.mem_Icc.mp h
  exact ⟨⟨x,(le_min_iff.mp y).1⟩,(le_min_iff.mp y).2⟩

theorem sum_shift {S : Finset ℤ} {N : ℕ} {a : ℤ}
    (b : ∀ x ∈ S, 0 ≤ x-a ∧ (x-a).toNat ≤ N) (f : ℕ → ℕ) :
    (∑ x ∈ S, f (x-a).toNat) ≤ ∑ j ∈ Finset.range (N+1), f j := by
  apply Finset.sum_le_sum_of_injOn (fun x : ℤ => (x-a).toNat)
  · intro x hx y hy eq
    change (x-a).toNat = (y-a).toNat at eq
    have := b x hx
    have := b y hy
    omega
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range_succ_iff.mpr (b x hx).2
  · exact fun _ _ => le_rfl
  exact fun _ _ _ => Nat.zero_le _

theorem sum_toNat {S : Finset ℤ} {N : ℕ}
    (b : ∀ x ∈ S, 0 ≤ x ∧ x.toNat ≤ N) (f : ℕ → ℕ) :
    (∑ x ∈ S, f x.toNat) ≤ ∑ j ∈ Finset.range (N+1), f j := by
  simpa only [sub_zero] using sum_shift (S := S) (N := N) (a := 0)
    (by simpa only [sub_zero] using b) f

theorem down_sum (r : VectorZ ι n) (f : ℕ → ℕ) :
    (∑ x ∈ downTrials r, f x.toNat) ≤ ∑ j ∈ Finset.range ((r none).toNat+1), f j :=
  sum_toNat (fun _ h => ⟨(down_bounds h).1,Int.toNat_le_toNat (down_bounds h).2⟩) f

theorem up_sum (r : VectorZ ι n) (f : ℕ → ℕ) :
    (∑ x ∈ upTrials r, f (x-r none).toNat) ≤
      ∑ j ∈ Finset.range (((n : ℤ)-r none).toNat+1), f j :=
  sum_shift (fun _ h => ⟨sub_nonneg.mpr (up_bounds h).1,
    Int.toNat_le_toNat (sub_le_sub_right (up_bounds h).2 _)⟩) f

/-- The complementary shapes in the meeting sum form a subset of
the antidiagonal in Vandermonde's identity. -/
theorem meet_shapes_sum (r : VectorZ ι n) (h : 0 ≤ r none ∧ r none ≤ n) :
    (∑ z ∈ trials r, (r none).toNat.choose z.toNat *
      ((n : ℤ)-r none).toNat.choose (r none-z).toNat) ≤ n.choose (r none).toNat := by
  conv_rhs =>
    arg 1
    rw [← show (r none).toNat + ((n : ℤ)-r none).toNat = n by omega]
  rw [Nat.add_choose_eq]
  apply Finset.sum_le_sum_of_injOn (fun z : ℤ => (z.toNat,(r none-z).toNat))
  · intro x hx y hy eq
    have := meet_center (trial_center hx)
    have := meet_center (trial_center hy)
    have := (Prod.mk.inj eq).1
    omega
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    have := meet_center (trial_center hx)
    exact Finset.mem_antidiagonal.mpr (show x.toNat + (r none-x).toNat = _ by omega)
  · exact fun _ _ => le_rfl
  exact fun _ _ _ => Nat.zero_le _

/-- For the capped upper search, the missing factor in Vandermonde
is at least one since the complementary height lies in `[0,R]`. -/
theorem cap_shapes_sum (r : VectorZ ι n) (h : 0 ≤ r none ∧ r none ≤ n) :
    (∑ z ∈ capTrials r, ((n : ℤ)-r none).toNat.choose (z-r none).toNat) ≤
      n.choose (r none).toNat := by
  conv_rhs =>
    arg 1
    rw [← show ((n : ℤ)-r none).toNat + (r none).toNat = n by omega]
  rw [Nat.add_choose_eq]
  apply Finset.sum_le_sum_of_injOn (fun z : ℤ => ((z-r none).toNat,(2*r none-z).toNat))
  · intro x hx y hy eq
    have := cap_bounds hx
    have := cap_bounds hy
    have := (Prod.mk.inj eq).1
    omega
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    have := cap_bounds hx
    exact Finset.mem_antidiagonal.mpr
      (show (x-r none).toNat + (2*r none-x).toNat = _ by omega)
  · intro x hx
    have := cap_bounds hx
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by dsimp; omega))
  exact fun _ _ _ => Nat.zero_le _

end ThreePlane.Compute.LR.DP
