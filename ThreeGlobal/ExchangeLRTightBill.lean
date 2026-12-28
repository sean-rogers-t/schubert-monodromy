module

public import ThreeGlobal.ExchangeLRCostRounds

/-!
# Bounding charged transitions over a whole trial interval

The two rectangles together have at most `n` ambient dimensions and
total height at most `h`. One term of Vandermonde's identity therefore
bounds their combined shape count. At suffix length `j` the score
interval has at most `2 j h n + 1` values. Sum this linear bound over
suffixes and use the entire interval's menu count once per arm.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast.Cost.Tight

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm DP

variable {ι : Type} {n h d B : ℕ} {f : Fee}

/-- Largest single binomial coefficient of row `n` through column `h`. -/
def shapes (n h : ℕ) := n.choose (min h (n/2))

private theorem rising {i j : ℕ} (a : i ≤ j) (b : j ≤ n/2) :
    n.choose i ≤ n.choose j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero a]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le a with rfl|lt
    · exact le_rfl
    exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left b)

theorem shapes_bound {a b : ℕ} (ambient : a ≤ n) (height : b ≤ h) :
    a.choose b ≤ shapes n h := by
  apply (Nat.choose_le_choose b ambient).trans
  unfold shapes
  rcases le_total h (n/2) with small|large
  · rw [min_eq_left small]
    exact rising height small
  rw [min_eq_right large]
  exact Nat.choose_le_middle _ _

theorem shapes_mono {H : ℕ} (e : h ≤ H) : shapes n h ≤ shapes n H :=
  shapes_bound le_rfl ((min_le_left ..).trans e)

theorem shapes_le (n h : ℕ) : shapes n h ≤ (n+1)^h :=
  choose_small (Nat.le_succ n) (min_le_left ..) (Nat.succ_pos n)

/-- Sum of the score counts for suffix lengths zero through `d-1`. -/
def scores (n h d : ℕ) := d * ((d-1) * h * n + 1)

theorem scores_succ (n h d : ℕ) :
    scores n h (d+1) = d * (2*h*n) + 1 + scores n h d := by
  cases d with
  | zero => simp [scores]
  | succ d =>
    simp only [scores,Nat.succ_sub_one]
    ring

variable [DecidableEq ι] {T : DP.Task ι n} {z U V : ℤ}

/-- The same `h` controls the support fees and the combined shape count. -/
structure Trial (T : DP.Task ι n) (z : ℤ) (h : ℕ) : Prop where
  left : T.first.height z + T.first.width z ≤ n ∧ T.first.height z ≤ h
  right : T.second.height z + T.second.width z ≤ n ∧ T.second.height z ≤ h
  retained : ∀ l : List ι,
    (DP.compute Product.transition Product.transition (T.offered z) l).length ≤
      (l.length * (2*h*n) + 1) * shapes n h

theorem trial_of_limits (a : T.Limits z U V) (src : U.toNat ≤ 2*h) (tgt : V.toNat ≤ n)
    (dim : (T.first.ambient none).toNat + (T.second.ambient none).toNat ≤ n)
    (height : T.first.height z + T.second.height z ≤ h) :
    Trial T z h := by
  constructor
  · rw [Spec.dimensions a.first]
    omega
  · rw [Spec.dimensions a.second]
    omega
  intro l
  have span : (U * V).toNat ≤ 2*h*n := by
    rw [Int.toNat_mul a.nonneg (a.target.1.trans a.target.2)]
    exact Nat.mul_le_mul src tgt
  apply (a.compute_le l).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left _ span) le_rfl)
    (choose_product.trans (shapes_bound dim height))

/-- One arm at one trial, retaining the actual choice count. -/
theorem Trial.step (a : Trial T z h) (hf : Fits f n h B) (i : ι) (l : List ι) :
    (((T.offered z i).map fun t =>
      ((DP.compute Product.transition Product.transition (T.offered z) l).map (pay f t)).sum).sum) ≤
      (T.choices z i).length * ((l.length * (2*h*n) + 1) * shapes n h * (1+B+B)) := by
  have choices : (T.offered z i).length ≤ (T.choices z i).length := by
    rw [Task.offered,List.length_map]
    exact List.length_filter_le ..
  refine le_trans (items_bound _ _ ?_) (Nat.mul_le_mul_right _ choices)
  intro t _
  refine le_trans (items_bound _ _ ?_) (Nat.mul_le_mul_right _ (a.retained l))
  intro s _
  exact Nat.add_le_add (Nat.add_le_add le_rfl (hf a.left.1 a.left.2 _ _))
    (hf a.right.1 a.right.2 _ _)

/-- Summation over all trial centers is performed before charging an arm. -/
theorem interval (hf : Fits f n h B) (S : Finset ℤ) (T : DP.Task ι n) {M : ℕ}
    (ok : ∀ z ∈ S, Trial T z h)
    (menus : ∀ i, (∑ z ∈ S, (T.choices z i).length) ≤ M) (l : List ι) :
    (∑ z ∈ S, bill f (T.offered z) l) ≤
      scores n h l.length * M * shapes n h * (1+B+B) := by
  induction l with
  | nil => simp [bill,scores]
  | cons i l ih =>
    have one := Finset.sum_le_sum (fun z hz => (ok z hz).step hf i l)
    rw [← Finset.sum_mul] at one
    simp only [bill,Finset.sum_add_distrib,List.length_cons,scores_succ]
    apply (Nat.add_le_add (one.trans (Nat.mul_le_mul_right _ (menus i))) ih).trans
    exact le_of_eq (by ring)

end ThreePlane.Compute.LR.Fast.Cost.Tight
