module

public import ThreeGlobal.ExchangeComplexityPath

/-! Use one grade restriction even across a pair of rectangles. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}

theorem two_layers {s t : ℕ} (dim : k+m+(s+t) ≤ N) (ht : k+s ≤ H) :
    DP.breadth k m * DP.breadth s t ≤ layer N H := by
  apply (Nat.mul_le_mul (Shift.breadth_le_width ..) (Shift.breadth_le_width ..)).trans
  rw [Product.Hybrid.width,Product.Hybrid.width,layer]
  by_cases both : k+s = 0
  · have hk : k = 0 := by omega
    have hs : s = 0 := by omega
    rw [hk,hs,Nat.zero_sub,Nat.choose_zero_right,Nat.choose_zero_right,one_mul]
    exact Nat.choose_pos (by omega)
  apply DP.choose_product.trans
  apply shapes_bound <;> omega

variable [DecidableEq ι]

theorem emissions {s t : ℕ} (menu : DP.Menu ι n k m s t) (l : List ι)
    (dim : k+m+(s+t) ≤ N) (ht : k+s ≤ H) :
    DP.candidates menu l ≤ bill (fun _ _ => 0) menu l * layer N H := by
  have widths := two_layers dim ht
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

theorem emitted_at (e : Fin d ≃ ι) (o : Ordinary r) (b : (r none).toNat ≤ H) (hn : n ≤ N) :
    volume e r ≤ Cost.round (fun _ _ => 0) e r * layer N H := by
  have hc := o.central_range
  dsimp only [volume,Cost.round]
  rw [Nat.add_mul,Nat.add_mul,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum fun z hz => ?_)
    (Finset.sum_le_sum fun z hz => ?_)) (Finset.sum_le_sum fun z hz => ?_)
  · have hit := DP.meet_center (DP.trial_center hz)
    apply emissions
    · change z.toNat + ((r none).toNat-z.toNat) +
        ((r none-z).toNat + (((n : ℤ)-r none).toNat-(r none-z).toNat)) ≤ N
      omega
    change z.toNat + (r none-z).toNat ≤ H
    omega
  · have hit := DP.down_bounds hz
    apply emissions
    · change z.toNat + ((r none).toNat-z.toNat) + (0+0) ≤ N
      omega
    change z.toNat + 0 ≤ H
    omega
  have hit := DP.cap_bounds hz
  apply emissions
  · change (z-r none).toNat + (((n : ℤ)-r none).toNat-(z-r none).toNat) + (0+0) ≤ N
    omega
  change (z-r none).toNat + 0 ≤ H
  omega

def listed (a N D : ℕ) := passes a N D * layer N (height a N)

variable [Encodable ι]

theorem emitted_bound (s : Shape p n m) (e : Fin d ≃ ι)
    (hk : k ≤ a) (hn : n ≤ N) (hd : d ≤ D) :
    Fast.candidates s e ≤ listed a N D := by
  apply le_trans _ (Nat.mul_le_mul_right _ (attempts_bound s e hk hn hd))
  have step (x) (hx : x ∈ Fast.trace s e) :=
    emitted_at e (trace_bound s e hx).1 (path_rank s e hk hn hx) hn
  unfold Fast.candidates attempts allRounds
  suffices ∀ l : List (VectorZ ι n), l ⊆ Fast.trace s e →
      (l.map (volume e)).sum ≤ (l.map (Cost.round (fun _ _ => 0) e)).sum * layer N (height a N)
      from this _ (fun _ h => h)
  intro l sub
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (step x (sub List.mem_cons_self))
      (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))


def billAt (a N D : ℕ) :=
  let B := fee N (height a N)
  passes a N D * (1+B+B) + degreeCost a N D + nodeCost a N D

theorem bill_bound (s : Shape p n m) (e : Fin d ≃ ι)
    (hk : k ≤ a) (hn : n ≤ N) (hd : d ≤ D) :
    Cost.charge s e ≤ billAt a N D :=
  Nat.add_le_add (Nat.add_le_add (search s e hk hn hd (fits hn le_rfl))
    (degrees_bound s e hk hn hd)) (nodes_bound s e hk hn hd)

end ThreePlane.Compute.LR.Complexity
