module

public import ThreeGlobal.ExchangeLRDPBoundBands
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Meeting bounds summed over the whole trial interval

The solver may return early. Summing over every integer center in the
trial interval gives an upper bound independent of that early return.
For each arm this costs at most `2^R` assignments in total across the
centers, where `R` is the central input rank.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open Product ThreePlane.Exchange.Algorithm.Joint.Fast

variable {ι : Type} {n : ℕ} {r : VectorZ ι n} {z : ℤ}

def trials (r : VectorZ ι n) : Finset ℤ :=
  Finset.Icc (meetMin r none) (r none - 2)

theorem trial_center (h : z ∈ trials r) : meetMin r none ≤ z ∧ z ≤ r none := by
  obtain ⟨u,v⟩ := Finset.mem_Icc.mp h
  exact ⟨u,by omega⟩

private theorem on_trials (h : z ∈ trials r) : 0 ≤ z ∧ z ≤ r none := by
  have e := trial_center h
  exact ⟨(meet_center e).1,e.2⟩

theorem trial_sum (r : VectorZ ι n) :
    (∑ z ∈ trials r, (r none).toNat.choose z.toNat) ≤ 2^(r none).toNat := by
  rw [← Nat.sum_range_choose]
  apply Finset.sum_le_sum_of_injOn Int.toNat
  · intro x hx y hy e
    have := on_trials hx
    have := on_trials hy
    omega
  · intro p h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    have := on_trials hx
    rw [Finset.mem_range]
    omega
  · exact fun _ _ => le_rfl
  exact fun _ _ _ => Nat.zero_le _

variable [Fintype ι]

theorem Ordinary.foot (o : Ordinary r) (i : ι) : r (some (i,0)) = 0 := by
  obtain ⟨_,_,⟨P⟩⟩ := o.copy
  have hi : rk P.val ≤ dims ι n :=
    (rk_mono (show P.val ≤ ⊤ from le_top)).trans_eq rk_top
  rw [← P.property.2]
  exact le_antisymm (hi (some (i,0))) (rk_nonneg _ _)

theorem Ordinary.meet_choices (o : Ordinary r) (i : ι) (h : z ∈ trials r) :
    (Choices.meet r z i).length ≤ (r none).toNat.choose z.toNat :=
  meet_choice_le o.left i (o.foot i) (on_trials h)

theorem Ordinary.meet_choices_sum (o : Ordinary r) (i : ι) :
    (∑ z ∈ trials r, (Choices.meet r z i).length) ≤ 2^(r none).toNat :=
  (Finset.sum_le_sum (fun _ => o.meet_choices i)).trans (trial_sum r)

variable [DecidableEq ι]

theorem Ordinary.meet_compute (o : Ordinary r) (h : z ∈ trials r) (l : List ι) :
    (compute transition transition ((meetings r).offered z) l).length ≤
      (l.length * (n^2/4) + 1) * n.choose (r none).toNat :=
  meet_compute_le o.right (trial_center h) l

theorem Ordinary.meet_candidates (o : Ordinary r) (h : z ∈ trials r) (l : List ι) :
    candidates ((meetings r).offered z) l ≤
      (l.length * (r none).toNat.choose z.toNat) *
        ((l.length * (n^2/4) + 1) * (n.choose (r none).toNat)^2) := by
  apply (meet_candidates_le o.right (trial_center h) l).trans
  apply Nat.mul_le_mul_right
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (Nat.choose _ _)]
    exact Nat.add_le_add (o.meet_choices i h) ih

/-- Uncompressed candidate count over all labels and all possible center trials. -/
theorem Ordinary.meet_candidates_sum (o : Ordinary r) (l : List ι) :
    (∑ z ∈ trials r, candidates ((meetings r).offered z) l) ≤
      (l.length * 2^(r none).toNat) *
        ((l.length * (n^2/4) + 1) * (n.choose (r none).toNat)^2) := by
  apply (Finset.sum_le_sum fun z hz => o.meet_candidates hz l).trans
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (trial_sum r))

end ThreePlane.Compute.LR.DP
