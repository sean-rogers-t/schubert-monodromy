module

public import ThreeGlobal.ExchangeLRShiftEnvelope

/-!
# Candidate lists before compression

The shifted charge counts attempted state and ticket pairs. A single
attempt can emit a product of two support lengths. Both are confined
to one area each. Here we bound the original candidate count separately,
including collisions between distinct attempts.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm

variable {ι : Type} {n k m d h s t : ℕ} {r : VectorZ ι n}

namespace Cost.Shift

theorem breadth_le_width (k m : ℕ) : DP.breadth k m ≤ Product.Hybrid.width k m :=
  Finset.sup_le fun b _ => Product.Hybrid.layer_bound k m b

theorem breadth_le_pow (h : k+m ≤ n) :
    DP.breadth k m ≤ (n+1)^(k-1) := by
  apply (breadth_le_width k m).trans
  unfold Product.Hybrid.width
  exact choose_small (by omega) le_rfl (by omega)

variable [DecidableEq ι]

theorem candidates_le_bill (menu : DP.Menu ι n k m s t) (l : List ι)
    (left : k+m ≤ n) (right : s+t ≤ n) (height : k+s ≤ h) :
    DP.candidates menu l ≤ bill (fun _ _ => 0) menu l * (n+1)^(h-1) := by
  have widths : DP.breadth k m * DP.breadth s t ≤ (n+1)^(h-1) := by
    apply (Nat.mul_le_mul (breadth_le_pow left) (breadth_le_pow right)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  induction l with
  | nil => simp [DP.candidates,bill]
  | cons i l ih =>
    rw [DP.candidates,bill,Nat.add_mul]
    refine Nat.add_le_add ?_ ih
    apply (DP.unpruned_le ..).trans
    unfold pay
    simp only [Nat.add_zero,List.map_const',List.sum_replicate,smul_eq_mul,Nat.mul_one]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ widths)

open DP (Ordinary trials downTrials capTrials meetings downward upward labels)

variable [Fintype ι]

theorem volume_le_round (e : Fin d ≃ ι) (o : Ordinary r) (b : (r none).toNat ≤ h) :
    volume e r ≤ round (fun _ _ => 0) e r * (n+1)^(h-1) := by
  have hc := o.central_range
  dsimp only [volume,round]
  rw [Nat.add_mul,Nat.add_mul,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum fun z hz => ?_)
    (Finset.sum_le_sum fun z hz => ?_)) (Finset.sum_le_sum fun z hz => ?_)
  · have hit := DP.meet_center (DP.trial_center hz)
    have a := Tight.meet_trial o b hz
    apply candidates_le_bill _ _ a.left.1 a.right.1
    change z.toNat + (r none-z).toNat ≤ h
    omega
  · have hit := DP.down_bounds hz
    apply candidates_le_bill
    · change z.toNat + ((r none).toNat-z.toNat) ≤ n
      omega
    · exact Nat.zero_le _
    change z.toNat + 0 ≤ h
    omega
  have hit := DP.cap_bounds hz
  apply candidates_le_bill
  · change (z-r none).toNat + (((n : ℤ)-r none).toNat-(z-r none).toNat) ≤ n
    omega
  · exact Nat.zero_le _
  change (z-r none).toNat + 0 ≤ h
  omega

end Cost.Shift

open ThreePlane.Duality Cost

variable [Fintype ι] [Encodable ι] [DecidableEq ι] {p : ι → Fin k → ℕ}

theorem candidates_le_attempts (s : Shape p n m) (e : Fin d ≃ ι) :
    candidates s e ≤ attempts s e * (n+1)^(heightLimit k-1) := by
  have step (x) (hx : x ∈ trace s e) := by
    obtain ⟨o,_,_,b⟩ := trace_bound s e hx
    exact Shift.volume_le_round e o (b.trans (bound_le ..))
  unfold candidates attempts allRounds
  suffices ∀ l : List (VectorZ ι n), l ⊆ trace s e →
      (l.map (volume e)).sum ≤ (l.map (round (fun _ _ => 0) e)).sum * (n+1)^(heightLimit k-1)
      from this _ (fun _ h => h)
  intro l sub
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (step x (sub List.mem_cons_self))
      (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))

/-- Ambient degree at most twice the height bound minus one. -/
theorem candidates_shifted (s : Shape p n m) (e : Fin d ≃ ι) :
    candidates s e ≤ shiftedPairBound k 0 1 * d^2 * (n+1)^(2*heightLimit k-1) := by
  have a := (attempts_shifted s e).trans
    ((shiftedPairBound_le le_rfl le_rfl le_rfl).trans (shiftedPairBound_scale k n d))
  apply (candidates_le_attempts s e).trans
  apply (Nat.mul_le_mul_right _ a).trans_eq
  rw [Nat.mul_assoc _ ((n+1)^heightLimit k),← pow_add,
    show heightLimit k + (heightLimit k-1) = 2*heightLimit k-1 by omega]

end ThreePlane.Compute.LR.Fast
