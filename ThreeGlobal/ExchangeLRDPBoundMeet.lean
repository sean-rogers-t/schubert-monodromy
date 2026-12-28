module

public import ThreeGlobal.ExchangeLRDPBoundTask
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The meeting computation

Let `R` be the rank at the center and `z` the current trial dimension.
Each arm has score interval of width `z (n-R)`, at most `n²/4`. Both
rectangles together contribute at most `n.choose R` distinct shape
pairs by one term of Vandermonde's identity. No enumeration of full
arm vectors is involved in this estimate.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.DP

open ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange.Algorithm
open Product Joint.Fast

variable {ι : Type} {n : ℕ} {r : VectorZ ι n} {z : ℤ}

theorem meet_center (hz : meetMin r none ≤ z ∧ z ≤ r none) :
    0 ≤ z ∧ z ≤ r none ∧ 0 ≤ r none - z ∧ r none - z ≤ n - r none := by
  change max 0 (r none + r none - (n : ℤ)) ≤ z ∧ _ at hz
  omega

theorem meet_limits (inc : Inside.Increasing (dims ι n - r))
    (hz : meetMin r none ≤ z ∧ z ≤ r none) :
    (meetings r).Limits z z (n - r none) := by
  obtain ⟨pos,le,lo,hi⟩ := meet_center hz
  refine ⟨⟨pos,le⟩,⟨lo,hi⟩,pos,?_,?_,?_⟩
  · change 0 ≤ (n : ℤ) - (r none + r none - z) ∧
      (n : ℤ) - (r none + r none - z) ≤ n - r none
    omega
  · intro i a p _
    exact ⟨(p.1 0).1,fun j => p.2 (some j),p.2 none⟩
  intro i a p q j
  let v : ArmVertex ι n := some (i,j)
  have h : r v - a j ≤ dims ι n v - r v := (q.1 j).2
  have e : a j ≤ r v := (p.1 j).2
  have t : dims ι n v - r v ≤ n - r none := inc.center i j
  change 0 ≤ dims ι n v - (r v + r v - a j) ∧
    dims ι n v - (r v + r v - a j) ≤ n - r none
  omega

theorem quarter {a b N : ℕ} (h : a + b ≤ N) : a*b ≤ N^2/4 := by
  have sq := Nat.pow_le_pow_left h 2
  have le : 4*(a*b) ≤ N^2 := by
    rcases le_total a b with h|h
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  omega

theorem meet_span (hz : meetMin r none ≤ z ∧ z ≤ r none) :
    (z*(n-r none)).toNat ≤ n^2/4 := by
  have := meet_center hz
  rw [Int.toNat_mul (by omega) (by omega)]
  exact quarter (by omega)

theorem meet_score_le (inc : Inside.Increasing (dims ι n - r))
    (hz : meetMin r none ≤ z ∧ z ≤ r none) {i : ι} {a : (meetings r).Slot z}
    (h : a ∈ (meetings r).offered z i) :
    a.score.natAbs ≤ n^2/4 :=
  ((meet_limits inc hz).score_abs h).trans (meet_span hz)

theorem choose_product {a b i j : ℕ} :
    a.choose i * b.choose j ≤ (a+b).choose (i+j) := by
  rw [Nat.add_choose_eq]
  have mem : (i,j) ∈ Finset.antidiagonal (i+j) := Finset.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun p => a.choose p.1 * b.choose p.2)
    (fun _ _ => Nat.zero_le _) mem

theorem meet_shapes (hz : meetMin r none ≤ z ∧ z ≤ r none) :
    (r none).toNat.choose z.toNat * ((n : ℤ)-r none).toNat.choose (r none-z).toNat ≤
      n.choose (r none).toNat := by
  have := meet_center hz
  refine choose_product.trans (le_of_eq ?_)
  rw [show (r none).toNat + ((n : ℤ)-r none).toNat = n by omega,
    show z.toNat + (r none-z).toNat = (r none).toNat by omega]

variable [DecidableEq ι]

/-- A common bound at every trial dimension and every processed prefix.
Only the length of the prefix enters the linear factor. -/
theorem meet_compute_le (inc : Inside.Increasing (dims ι n - r))
    (hz : meetMin r none ≤ z ∧ z ≤ r none) (l : List ι) :
    (compute transition transition ((meetings r).offered z) l).length ≤
      (l.length * (n^2/4) + 1) * n.choose (r none).toNat := by
  apply ((meet_limits inc hz).compute_le l).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left _ (meet_span hz)) le_rfl)
    (meet_shapes hz)

theorem meet_arena_le (inc : Inside.Increasing (dims ι n - r))
    (hz : meetMin r none ≤ z ∧ z ≤ r none) (l : List ι) (d : ℤ) :
    (arena ((meetings r).offered z) l d).length ≤ n.choose (r none).toNat := by
  have lim := meet_limits inc hz
  apply (arena_le ..).trans
  rw [Spec.dimensions lim.first,Spec.dimensions lim.second]
  exact meet_shapes hz

/-- Candidate count entering compression at the next arm, also
uniform in the central trial dimension. -/
theorem meet_next_le (inc : Inside.Increasing (dims ι n - r))
    (hz : meetMin r none ≤ z ∧ z ≤ r none) (i : ι) (l : List ι) :
    (unpruned ((meetings r).offered z) i
      (compute transition transition ((meetings r).offered z) l)).length ≤
      (Choices.meet r z i).length *
        ((l.length * (n^2/4) + 1) * (n.choose (r none).toNat)^2) := by
  have lim := meet_limits inc hz
  have e : ((meetings r).offered z i).length ≤ (Choices.meet r z i).length := by
    rw [Task.offered,List.length_map]
    exact List.length_filter_le _ _
  apply (unpruned_le ..).trans
  rw [pow_two (n.choose (r none).toNat),← Nat.mul_assoc (l.length * _ + 1)]
  apply Nat.mul_le_mul e
  apply Nat.mul_le_mul (meet_compute_le inc hz l)
  apply (Nat.mul_le_mul (breadth_le ..) (breadth_le ..)).trans
  rw [Spec.dimensions lim.first,Spec.dimensions lim.second]
  exact meet_shapes hz

theorem meet_candidates_le (inc : Inside.Increasing (dims ι n - r))
    (hz : meetMin r none ≤ z ∧ z ≤ r none) (l : List ι) :
    candidates ((meetings r).offered z) l ≤
      (l.map fun i => (Choices.meet r z i).length).sum *
        ((l.length * (n^2/4) + 1) * (n.choose (r none).toNat)^2) := by
  induction l with
  | nil => simp [candidates]
  | cons i l ih =>
    rw [candidates,List.map_cons,List.sum_cons,Nat.add_mul,List.length_cons]
    apply (Nat.add_le_add (meet_next_le inc hz i l) ih).trans
    gcongr <;> omega

end ThreePlane.Compute.LR.DP
