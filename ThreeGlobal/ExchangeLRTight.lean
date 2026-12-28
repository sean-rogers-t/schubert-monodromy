module

public import ThreeGlobal.ExchangeLRTightBill

/-!
# Charged search at fixed height

Sum each arm's possible tickets over the meeting, lower and capped
upper intervals. Their total depends on the height alone. The retained
shape factor is a single binomial coefficient. At fixed height `H`,
the search estimate before support fees has degree at most `H+1` in
the ambient dimension and at most two in the label count.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast.Cost

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm DP

variable {ι : Type} {n k m d h B : ℕ} {r c w : VectorZ ι n} {z : ℤ} {f : Fee}

namespace Tight

/-- The combined menu count per arm for all three searches. -/
def menus (h : ℕ) :=
  2^h + (h+h+1).choose (h+1) + (2*h+(h+1)+1).choose (h+1+1)

private theorem shift {a b c d : ℕ} (col : b ≤ d) (room : a + (d-b) ≤ c) :
    a.choose b ≤ c.choose d := by
  have p := choose_product (a := a) (i := b) (b := d-b) (j := d-b)
  rw [Nat.choose_self,Nat.mul_one,Nat.add_sub_of_le col] at p
  exact p.trans (Nat.choose_le_choose _ room)

theorem menus_mono {H : ℕ} (e : h ≤ H) : menus h ≤ menus H := by
  refine Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right Nat.zero_lt_two e) ?_) ?_
  all_goals apply shift <;> omega

/-- Uniform charge before the factor for the two support calculations. -/
def stage (n h d : ℕ) := scores n h d * menus h * shapes n h

theorem stage_mono {H : ℕ} (e : h ≤ H) : stage n h d ≤ stage n H d := by
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ (menus_mono e)) (shapes_mono e)
  unfold scores
  gcongr

variable [Fintype ι] [DecidableEq ι]

theorem meet_trial (o : Ordinary r) (b : (r none).toNat ≤ h) (hz : z ∈ trials r) :
    Trial (meetings r) z h := by
  have hc := o.central_range
  have hit := trial_center hz
  have ht := meet_center hit
  apply trial_of_limits (meet_limits o.right hit)
  · omega
  · omega
  · change (r none).toNat + ((n : ℤ)-r none).toNat ≤ n
    omega
  change z.toNat + (r none-z).toNat ≤ h
  omega

theorem down_trial (o : Ordinary r) (b : (r none).toNat ≤ h)
    (a : 0 ≤ c ∧ c ≤ dims ι n - r) (hz : z ∈ downTrials r) :
    Trial (downward r c) z h := by
  have hc := o.central_range
  have hit := down_bounds hz
  apply trial_of_limits (down_limits o.right a hit)
  · omega
  · omega
  · change (r none).toNat + 0 ≤ n
    omega
  change z.toNat + 0 ≤ h
  omega

theorem cap_trial (o : Ordinary r) (b : (r none).toNat ≤ h)
    (a : 0 ≤ w ∧ Inside.Increasing w ∧ w none ≤ 2*r none) (hz : z ∈ capTrials r) :
    Trial (upward r w) z h := by
  have hc := o.central_range
  have hit := cap_bounds hz
  apply trial_of_limits (up_limits o.right ⟨a.1,a.2.1⟩ hit.1)
  · have := a.2.2
    omega
  · omega
  · change ((n : ℤ)-r none).toNat + 0 ≤ n
    omega
  change (z-r none).toNat + 0 ≤ h
  omega

end Tight

open Tight
variable [Fintype ι] [Encodable ι] [DecidableEq ι]

theorem round_tight (hf : Fits f n h B) (e : Fin d ≃ ι) (o : Ordinary r)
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

/-- The exponent and the summed menu factor depend only on the chosen side. -/
def tight (k n d : ℕ) :=
  let H := 2^(k/2-2)*k
  (k/2-1) * stage n H d

theorem allRounds_tight (s : Shape p n m) (e : Fin d ≃ ι)
    (hf : Fits f n (rowBound k m d) B) :
    allRounds f s e ≤ tight k n d * (1+B+B) := by
  have step (x) (hx : x ∈ trace s e) := by
    obtain ⟨o,_,many,b⟩ := trace_bound s e hx
    exact round_tight hf e o many b
  have cap := cap_depth k m d
  have hr : rowBound k m d ≤ 2^(k/2-2)*k :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_right cap _))
  apply (items_bound _ _ step).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    ((trace_length s e).trans (Nat.sub_le_sub_right cap _)) (stage_mono hr))

theorem attempts_tight (s : Shape p n m) (e : Fin d ≃ ι) :
    attempts s e ≤ tight k n d := by
  have t := allRounds_tight s e (f := fun _ _ => 0) (B := 0)
    (fun {_ _} _ _ _ _ => le_rfl)
  simpa only [Nat.add_zero,Nat.mul_one,attempts] using t

theorem tight_le_pow (k n d : ℕ) :
    let H := 2^(k/2-2)*k
    tight k n d ≤ (k/2-1) * (d * ((d-1)*H*n+1) * menus H * (n+1)^H) :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (shapes_le ..))

end ThreePlane.Compute.LR.Fast.Cost
