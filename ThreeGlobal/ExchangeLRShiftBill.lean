module

public import ThreeGlobal.ExchangeLRShiftTrials
public import ThreeGlobal.ExchangeLRCostTotal

/-!
# Charging the shifted frontiers

The score contribution to each suffix bound involves the height
squared. At fixed height the remaining dependence on the ambient
dimension is one binomial coefficient for all retained shape pairs.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast.Cost

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm DP

variable {ι : Type} {n k m d h B : ℕ} {r : VectorZ ι n} {f : Fee}

namespace Shift

open Tight (scores scores_succ shapes shapes_mono menus menus_mono)

/-- Uniform charge before the factor for the two support calculations. -/
def stage (n h d : ℕ) := scores (min h n) h d * menus h * shapes n h

theorem stage_mono {H : ℕ} (e : h ≤ H) : stage n h d ≤ stage n H d := by
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ (menus_mono e)) (shapes_mono e)
  unfold scores
  gcongr

variable [DecidableEq ι] {T : DP.Task ι n} {z : ℤ}

/-- Cap the score parameter by the original ambient estimate when the
height bound is larger than the local ambient dimension. -/
theorem Trial.retained_min (a : Trial T z h) (l : List ι) :
    (DP.compute Product.transition Product.transition (T.offered z) l).length ≤
      (l.length * (2*h*min h n) + 1) * shapes n h := by
  rcases le_total h n with p|p
  · rw [min_eq_left p]
    exact a.retained l
  rw [min_eq_right p]
  exact a.basic.retained l

/-- One arm at one trial, retaining the actual choice count. -/
theorem Trial.step (a : Trial T z h) (hf : Fits f n h B) (i : ι) (l : List ι) :
    (((T.offered z i).map fun t =>
      ((DP.compute Product.transition Product.transition (T.offered z) l).map (pay f t)).sum).sum) ≤
      (T.choices z i).length * ((l.length * (2*h*min h n) + 1) * shapes n h * (1+B+B)) := by
  have choices : (T.offered z i).length ≤ (T.choices z i).length := by
    rw [Task.offered,List.length_map]
    exact List.length_filter_le ..
  refine le_trans (items_bound _ _ ?_) (Nat.mul_le_mul_right _ choices)
  intro t _
  refine le_trans (items_bound _ _ ?_) (Nat.mul_le_mul_right _ (a.retained_min l))
  intro s _
  exact Nat.add_le_add (Nat.add_le_add le_rfl (hf a.basic.left.1 a.basic.left.2 _ _))
    (hf a.basic.right.1 a.basic.right.2 _ _)

/-- Summation over all trial centers is performed before charging an arm. -/
theorem interval (hf : Fits f n h B) (S : Finset ℤ) (T : DP.Task ι n) {M : ℕ}
    (ok : ∀ z ∈ S, Trial T z h)
    (menus : ∀ i, (∑ z ∈ S, (T.choices z i).length) ≤ M) (l : List ι) :
    (∑ z ∈ S, bill f (T.offered z) l) ≤
      scores (min h n) h l.length * M * shapes n h * (1+B+B) := by
  induction l with
  | nil => simp [bill,scores]
  | cons i l ih =>
    have one := Finset.sum_le_sum (fun z hz => (ok z hz).step hf i l)
    rw [← Finset.sum_mul] at one
    simp only [bill,Finset.sum_add_distrib,List.length_cons,scores_succ]
    apply (Nat.add_le_add (one.trans (Nat.mul_le_mul_right _ (menus i))) ih).trans
    exact le_of_eq (by ring)

end Shift

open Shift
open Tight (menus menus_mono shapes_le)

variable [Fintype ι] [Encodable ι] [DecidableEq ι]

theorem round_shifted (hf : Fits f n h B) (e : Fin d ≃ ι) (o : Ordinary r)
    (many : 1 < Algorithm.degree r) (b : (r none).toNat ≤ h) :
    round f e r ≤ stage n h d * (1+B+B) := by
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
  have h₁ := near o e q m g
  have h₂ := down o e q (H := A) u.low
  have len : (labels e).length = d := List.length_ofFn
  dsimp only [round]
  rw [h₁,show r+r-rk (A.val ⊓ P.val) = rk (A.val ⊔ P.val) by
    rw [rk_sup,A.property.2,P.property.2],h₂]
  have a₁ := interval hf (trials r) (meetings r)
    (fun _ hz => meet_trial o b hz) o.meet_choices_sum (labels e)
  have a₂ := interval hf (downTrials r) (downward r (dims ι n - rk (A.val ⊔ P.val)))
    (fun _ hz => down_trial o b (exterior_bounds A P) hz)
    (o.down_choices_sum q A P) (labels e)
  have a₃ := interval hf (capTrials r) (upward r (rk (A.val ⊓ P.val) + rk U))
    (fun _ hz => cap_trial o b (window_bounds q A P u.low) hz)
    (o.cap_choices_sum q A P u.low) (labels e)
  apply (Nat.add_le_add (Nat.add_le_add a₁ a₂) a₃).trans
  rw [len,stage,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,
    ← Nat.mul_add,← Nat.mul_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (menus_mono b)))

open ThreePlane.Duality
variable {p : ι → Fin k → ℕ}

/-- Upper bound for all ticket and state pairs in the reduction. -/
def shifted (k n d : ℕ) :=
  (k/2-1) * stage n (heightLimit k) d

theorem allRounds_shifted (s : Shape p n m) (e : Fin d ≃ ι)
    (hf : Fits f n (rowBound k m d) B) :
    allRounds f s e ≤ shifted k n d * (1+B+B) := by
  have step (x) (hx : x ∈ trace s e) := by
    obtain ⟨o,_,many,b⟩ := trace_bound s e hx
    exact round_shifted hf e o many b
  apply (items_bound _ _ step).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    ((trace_length s e).trans (Nat.sub_le_sub_right (cap_depth k m d) _))
    (stage_mono (bound_le ..)))

theorem attempts_shifted (s : Shape p n m) (e : Fin d ≃ ι) :
    attempts s e ≤ shifted k n d := by
  have t := allRounds_shifted s e (f := fun _ _ => 0) (B := 0)
    (fun {_ _} _ _ _ _ => le_rfl)
  simpa only [Nat.add_zero,Nat.mul_one,attempts] using t

theorem shifted_le_pow (k n d : ℕ) :
    let H := heightLimit k
    shifted k n d ≤ (k/2-1) * (d * ((d-1)*H*H+1) * menus H * (n+1)^H) :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_left ..)) le_rfl)))
    (shapes_le ..))

theorem shifted_le_tight (k n d : ℕ) : shifted k n d ≤ tight k n d :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_right ..)) le_rfl))))

theorem supports_shifted (s : Shape p n m) (e : Fin d ≃ ι) :
    allRounds Product.Hybrid.transitionAdditions s e ≤
      shifted k n d * (1 + binary n (heightLimit k) + binary n (heightLimit k)) := by
  apply allRounds_shifted
  intro a b dim h x y
  exact (Product.Hybrid.transitionAdditions_budget x y).trans
    (Product.Hybrid.budget_le dim (h.trans (bound_le ..)))

def shiftedPolynomial (k n d : ℕ) :=
  let H := heightLimit k
  shifted k n d * (1 + binary n H + binary n H) +
    (one n d k + (k/2-1)*(2*one n d (2*H))) + (k/2-1)*(d*nodeBound n H)

theorem shiftedPolynomial_le_original (k n d : ℕ) :
    shiftedPolynomial k n d ≤ polynomial k n d :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (shifted_le_tight ..)) le_rfl) le_rfl

theorem charge_le_shifted (s : Shape p n m) (e : Fin d ≃ ι) :
    charge s e ≤ shiftedPolynomial k n d :=
  Nat.add_le_add (Nat.add_le_add (supports_shifted s e) (degrees_le s e)) (nodes_le s e)

end ThreePlane.Compute.LR.Fast.Cost
