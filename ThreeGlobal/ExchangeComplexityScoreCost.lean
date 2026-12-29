module

public import ThreeGlobal.ExchangeComplexityScoreTrace
public import ThreeGlobal.ExchangeComplexityStage

/-!
# Simultaneous charges for shape-only search

Count each attempted state and ticket pair, reserve both binary fees
even for failed attempts, and include every candidate before compression.
At fixed ambient dimension and height the dependence on the number of
labels is linear. Validation, comparison and memory costs are separate.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Score

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm DP
open Fast.Cost (Fee Fits pay items_bound)
open Fast.Cost.Tight (shapes shapes_bound)
open Complexity (menusAt menusAt_mono layer)

variable {ι : Type} {n k m s t d h B N H : ℕ} {r : VectorZ ι n} {f : Fee}

/-- Each positive height saves a row because the output has prescribed area.
We need only one such saving across the two rectangles. -/
theorem widths (dim : k+m+(s+t) ≤ N) (ht : k+s ≤ H) :
    breadth k m * breadth s t ≤ layer N H := by
  apply (Nat.mul_le_mul (Fast.Cost.Shift.breadth_le_width k m)
    (Fast.Cost.Shift.breadth_le_width s t)).trans
  unfold Product.Hybrid.width layer
  by_cases hz : k+s = 0
  · simp only [show k = 0 by omega,show s = 0 by omega,Nat.zero_sub,Nat.choose_zero_right,one_mul]
    exact Nat.choose_pos (by omega)
  exact choose_product.trans (shapes_bound (by omega) (by omega))

variable [DecidableEq ι]

def bill (f : Fee) (menu : Menu ι n k m s t) : List ι → ℕ
  | [] => 0
  | i :: l =>
    let v := compute Product.transition Product.transition menu l
    ((menu i).map fun a => (v.map (pay f a)).sum).sum +
      (unpruned menu i v).length + bill f menu l

variable {T : DP.Task ι n} {z : ℤ}

structure Trial (T : DP.Task ι n) (z : ℤ) (h : ℕ) : Prop where
  dim : T.first.height z + T.first.width z + (T.second.height z + T.second.width z) ≤ n
  ht : T.first.height z + T.second.height z ≤ h

theorem Trial.step (a : Trial T z h) (hf : Fits f n h B) (hn : n ≤ N) (hh : h ≤ H)
    (i : ι) (l : List ι) :
    let v := compute Product.transition Product.transition (T.offered z) l
    ((T.offered z i).map fun t => (v.map (pay f t)).sum).sum +
      (unpruned (T.offered z) i v).length ≤
    (T.choices z i).length * (shapes N H * (1+B+B+layer N H)) := by
  have choices : (T.offered z i).length ≤ (T.choices z i).length := by
    rw [Task.offered,List.length_map]
    exact List.length_filter_le ..
  have dim := a.dim
  have ht := a.ht
  have size := (compute_le Product.transition Product.transition (T.offered z) l).trans
    (choose_product.trans (shapes_bound (dim.trans hn) (ht.trans hh)))
  dsimp only
  apply le_trans _ (Nat.mul_le_mul_right _ choices)
  rw [Nat.mul_add (shapes N H),Nat.mul_add (T.offered z i).length]
  apply Nat.add_le_add
  · apply items_bound
    intro t _
    refine le_trans (items_bound _ _ ?_) (Nat.mul_le_mul_right _ size)
    intro u _
    exact Nat.add_le_add (Nat.add_le_add le_rfl (hf (by omega) (by omega) u.left t.left))
      (hf (by omega) (by omega) u.right t.right)
  exact (unpruned_le ..).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul size (widths (dim.trans hn) (ht.trans hh))))

theorem interval (hf : Fits f n h B) (hn : n ≤ N) (hh : h ≤ H)
    (S : Finset ℤ) (T : DP.Task ι n) {M : ℕ}
    (ok : ∀ z ∈ S, Trial T z h)
    (menus : ∀ i, (∑ z ∈ S, (T.choices z i).length) ≤ M) (l : List ι) :
    (∑ z ∈ S, bill f (T.offered z) l) ≤
      l.length * M * shapes N H * (1+B+B+layer N H) := by
  induction l with
  | nil => simp [bill]
  | cons i l ih =>
    have one := Finset.sum_le_sum (fun z hz => (ok z hz).step hf hn hh i l)
    rw [← Finset.sum_mul] at one
    simp only [bill,List.length_cons]
    rw [Finset.sum_add_distrib]
    apply (Nat.add_le_add (one.trans (Nat.mul_le_mul_right _ (menus i))) ih).trans
    exact le_of_eq (by ring)

variable [Fintype ι]

omit [DecidableEq ι] in
theorem meet_trial (o : Ordinary r) (b : (r none).toNat ≤ h) (hz : z ∈ trials r) :
    Trial (meetings r) z h := by
  have hc := o.central_range
  have hit := trial_center hz
  have ht := meet_center hit
  have lim := (meet_limits o.right hit)
  constructor
  · rw [Spec.dimensions lim.first,Spec.dimensions lim.second]
    change (r none).toNat + ((n : ℤ)-r none).toNat ≤ n
    omega
  change z.toNat + (r none-z).toNat ≤ h
  omega

omit [DecidableEq ι] in
theorem down_trial {c : VectorZ ι n} (o : Ordinary r) (b : (r none).toNat ≤ h)
    (a : 0 ≤ c ∧ c ≤ dims ι n - r) (hz : z ∈ downTrials r) :
    Trial (downward r c) z h := by
  have hc := o.central_range
  have hit := down_bounds hz
  have lim := (down_limits o.right a hit)
  constructor
  · rw [Spec.dimensions lim.first,Spec.dimensions lim.second]
    change (r none).toNat + 0 ≤ n
    omega
  change z.toNat + 0 ≤ h
  omega

omit [DecidableEq ι] in
theorem cap_trial {w : VectorZ ι n} (o : Ordinary r) (b : (r none).toNat ≤ h)
    (a : 0 ≤ w ∧ Inside.Increasing w ∧ w none ≤ 2*r none) (hz : z ∈ capTrials r) :
    Trial (upward r w) z h := by
  have hc := o.central_range
  have hit := cap_bounds hz
  have lim := (up_limits o.right ⟨a.1,a.2.1⟩ hit.1)
  constructor
  · rw [Spec.dimensions lim.first,Spec.dimensions lim.second]
    change ((n : ℤ)-r none).toNat + 0 ≤ n
    omega
  change (z-r none).toNat + 0 ≤ h
  omega

variable [Encodable ι]

/-- Include centers skipped through optional exits. Input agreement follows from `same_queries`. -/
def round (f : Fee) (e : Fin d ≃ ι) (r : VectorZ ι n) :=
  let a := meeting e r
  let c := dims ι n - (r + r - a)
  let w := a + DP.low e r c
  (∑ z ∈ trials r, bill f ((meetings r).offered z) (labels e)) +
    (∑ z ∈ downTrials r, bill f ((downward r c).offered z) (labels e)) +
    ∑ z ∈ capTrials r, bill f ((upward r w).offered z) (labels e)

theorem round_le_layer (hf : Fits f n h B) (e : Fin d ≃ ι) (o : Ordinary r)
    (many : 1 < Algorithm.degree r) (b : (r none).toNat ≤ h) (hn : n ≤ N) (hh : h ≤ H) :
    Score.round f e r ≤ d * menusAt N H * shapes N H * (1+B+B+layer N H) := by
  obtain ⟨ar,q,pos⟩ := o.copy
  have : Nontrivial (Fiber ar r) := by
    rw [degree_eq q] at many
    rcases subsingleton_or_nontrivial (Fiber ar r) with s|t
    · have small := Nat.card_eq_one_iff_unique.mpr ⟨s,pos⟩
      omega
    exact t
  obtain ⟨v,m⟩ := q.minimum
  obtain ⟨A,P,g⟩ := m.attains
  obtain ⟨U,R,u⟩ := window_exists q.free A.property.1 P.property.1
  have h₁ := DP.near o e q m g
  have h₂ := DP.down o e q (H := A) u.low
  have len : (labels e).length = d := List.length_ofFn
  dsimp only [Score.round]
  rw [h₁,show r+r-rk (A.val ⊓ P.val) = rk (A.val ⊔ P.val) by
    rw [rk_sup,A.property.2,P.property.2],h₂]
  have a₁ := interval hf hn hh (trials r) (meetings r)
    (fun _ hz => meet_trial o b hz) o.meet_choices_sum (labels e)
  have a₂ := interval hf hn hh (downTrials r) (downward r (dims ι n - rk (A.val ⊔ P.val)))
    (fun _ hz => down_trial o b (exterior_bounds A P) hz)
    (o.down_choices_sum q A P) (labels e)
  have a₃ := interval hf hn hh (capTrials r) (upward r (rk (A.val ⊓ P.val) + rk U))
    (fun _ hz => cap_trial o b (window_bounds q A P u.low) hz)
    (Complexity.cut_choices o q A P u.low) (labels e)
  apply (Nat.add_le_add (Nat.add_le_add a₁ a₂) a₃).trans
  rw [len,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,
    ← Nat.mul_add,← Nat.mul_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (menusAt_mono hn (b.trans hh))))


theorem round_le (hf : Fits f n h B) (e : Fin d ≃ ι) (o : Ordinary r)
    (many : 1 < Algorithm.degree r) (b : (r none).toNat ≤ h) (hn : n ≤ N) (hh : h ≤ H) :
    Score.round f e r ≤ d * menusAt N H * shapes N H * (1+B+B+shapes N H) :=
  (round_le_layer hf e o many b hn hh).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Complexity.layer_le N H) _))

end ThreePlane.Compute.LR.Score
