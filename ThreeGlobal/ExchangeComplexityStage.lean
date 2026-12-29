module

public import ThreeGlobal.ExchangeComplexityBudget

/-! Keep the actual upper endpoint in both the menu and node sums. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}

open DP
variable [Fintype ι] {K L : Type} [Field K] [Field L] [Algebra K L]
  {ar : ι → Arrows n L} {U : Packet ι n L}

theorem cut_nodes [CharZero K] (o : Ordinary r) (q : Problem K ar r)
    (X Y : Fiber ar r) (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U) (i : ι) :
    (∑ z ∈ capTrials r, armNodes (Choices.upperRule r (rk (X.val ⊓ Y.val) + rk U)) z i) ≤
      (n+2) * (min n (2*(r none).toNat) + ((r none).toNat+1) + 1).choose ((r none).toNat+1+1) := by
  apply (Finset.sum_le_sum fun _ hz => o.up_nodes q X Y u i
    ((o.nonneg none).trans (cap_bounds hz).1.1)).trans
  rw [← Finset.mul_sum,← Nat.sum_range_add_choose]
  apply Nat.mul_le_mul_left
  exact sum_toNat (fun _ h => ⟨(o.nonneg none).trans (cap_bounds h).1.1,
    by have := cap_bounds h; omega⟩) (fun x => (x + ((r none).toNat+1)).choose ((r none).toNat+1))

theorem cut_choices [CharZero K] (o : Ordinary r) (q : Problem K ar r)
    (X Y : Fiber ar r) (u : Lower ar X.val (dims ι n - rk (X.val ⊔ Y.val)) U) (i : ι) :
    (∑ z ∈ capTrials r, (Choices.upper r (rk (X.val ⊓ Y.val) + rk U) z i).length) ≤
      (min n (2*(r none).toNat) + ((r none).toNat+1) + 1).choose ((r none).toNat+1+1) := by
  apply (Finset.sum_le_sum fun _ hz => o.up_choices q X Y u i
    ((o.nonneg none).trans (cap_bounds hz).1.1)).trans
  rw [← Nat.sum_range_add_choose]
  exact sum_toNat (fun _ h => ⟨(o.nonneg none).trans (cap_bounds h).1.1,
    by have := cap_bounds h; omega⟩) (fun x => (x + ((r none).toNat+1)).choose ((r none).toNat+1))

def stageAt (n h d : ℕ) := scores (min h n) h d * menusAt n h * shapes n h

theorem stageAt_mono (hn : n ≤ N) (hh : h ≤ H) (hd : d ≤ D) :
    stageAt n h d ≤ stageAt N H D := by
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ (menusAt_mono hn hh)) (shapes_mono₂ hn hh)
  unfold scores
  gcongr

variable [Encodable ι] [DecidableEq ι] {f : Fee} {B : ℕ}

theorem round_at (hf : Fits f n h B) (e : Fin d ≃ ι) (o : Ordinary r)
    (many : 1 < Algorithm.degree r) (b : (r none).toNat ≤ h) :
    Cost.round f e r ≤ stageAt n h d * (1+B+B) := by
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
  dsimp only [Cost.round]
  rw [h₁,show r+r-rk (A.val ⊓ P.val) = rk (A.val ⊔ P.val) by
    rw [rk_sup,A.property.2,P.property.2],h₂]
  have a₁ := Shift.interval hf (trials r) (meetings r)
    (fun _ hz => Shift.meet_trial o b hz) o.meet_choices_sum (labels e)
  have a₂ := Shift.interval hf (downTrials r) (downward r (dims ι n - rk (A.val ⊔ P.val)))
    (fun _ hz => Shift.down_trial o b (exterior_bounds A P) hz)
    (o.down_choices_sum q A P) (labels e)
  have a₃ := Shift.interval hf (capTrials r) (upward r (rk (A.val ⊓ P.val) + rk U))
    (fun _ hz => Shift.cap_trial o b (window_bounds q A P u.low) hz)
    (cut_choices o q A P u.low) (labels e)
  apply (Nat.add_le_add (Nat.add_le_add a₁ a₂) a₃).trans
  rw [len,stageAt,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,
    ← Nat.mul_add,← Nat.mul_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (menusAt_mono le_rfl b)))


theorem local_at (e : Fin d ≃ ι) (o : Ordinary r) (many : 1 < Algorithm.degree r)
    (b : (r none).toNat ≤ h) (i : ι) : localNodes e r i ≤ (n+2) * menusAt n h := by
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
  dsimp only [localNodes]
  rw [h₁,show r+r-rk (A.val ⊓ P.val) = rk (A.val ⊔ P.val) by
    rw [rk_sup,A.property.2,P.property.2],h₂]
  apply (Nat.add_le_add (Nat.add_le_add (o.meet_nodes_sum i) (o.down_nodes_sum q A P i))
    (cut_nodes o q A P u.low i)).trans
  rw [← Nat.mul_add,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (menusAt_mono le_rfl b)

end ThreePlane.Compute.LR.Complexity
