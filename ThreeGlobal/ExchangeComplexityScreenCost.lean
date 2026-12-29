module

public import ThreeGlobal.ExchangeComplexityScreen
public import ThreeGlobal.ExchangeComplexityExponent

/-!
# The rank-zero search branch and its cost

On a successful row test, only the original degree is needed.
We count a conservative full scan of sorted prefixes as well as
the adaptive arithmetic charge for that degree.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}
open ThreePlane.Exchange.Algorithm.Extension
namespace Screen
open Joint (forecast)
open Adaptive (unitFee)
open Entrance (raw)

def allowance (k m d : ℕ) := d*(min k m)^2 +
  min (forecast .direct k m d) (forecast .shared k m d)

theorem scan_le (k m d : ℕ) : tests k m d ≤ d*(min k m)^2 := by
  unfold tests
  split
  next h => rw [min_eq_left h.2]
  exact Nat.zero_le _

theorem cost_domain (k m d : ℕ) (r : Joint.Route) :
    d * unitFee (k+m) (min k m) ≤ forecast r k m d := by
  have h : unitFee (k+m) (min k m) ≤ Joint.running r (min k m) (k+m) := by
    dsimp only [Joint.running]
    omega
  apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < Trace.depth k m d from Nat.succ_pos _))
  apply le_trans _ (le_max_right ..)
  exact le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right ..)

theorem core_bound (k m : ℕ) (l : Partitions) :
    coreCharge k m l ≤ allowance k m l.length := by
  rw [coreCharge]
  split
  · exact Nat.zero_le _
  apply Nat.add_le_add (scan_le ..)
  split
  next ok =>
    have side := (of_decide_eq_true ((Bool.and_eq_true _ _).mp ok).1).2
    apply le_trans _ (le_min (cost_domain k m _ .direct) (cost_domain k m _ .shared))
    exact Adaptive.top_le _ _ (le_min le_rfl side) le_rfl le_rfl
  exact Joint.spent_le ..

theorem bound (k m : ℕ) (l : Partitions) :
    spent k m l ≤ allowance k m l.length := by
  rw [spent]
  split
  · exact Nat.zero_le _
  split
  · apply (core_bound ..).trans_eq
    have len : (Simplify.dual k m l).length = l.length := by
      simp only [Simplify.dual,Simplify.write,List.length_map,List.length_ofFn]
    rw [len]
    simp only [allowance,forecast,Trace.depth,min_comm m k,Nat.add_comm m k]
  exact core_bound ..

theorem family_accepts (hk : 5 ≤ k) {b : ℕ} (hm : k+2*b ≤ m) :
    accepts k m (raw k m b) = true := by
  rw [accepts,Bool.and_eq_true,decide_eq_true_eq,Separation.Saving.check_eq]
  exact ⟨by omega,Separation.raw_clear k m b hm⟩

theorem family_value (hk : 5 ≤ k) {b : ℕ} (hm : k+2*b ≤ m) :
    solve k m (raw k m b) =
      Pieri.single (Score.Dyadic.degree (Product.ofShape (Entrance.shape hk hm) (Equiv.refl _))) := by
  have e := (validate_iff_validInput ..).mpr (Entrance.valid hk hm)
  simp only [solve,e,ite_eq_right (show ¬reflect k m by unfold reflect; omega)]
  rw [core]
  split
  next _ he => rw [e] at he; contradiction
  rw [ite_eq_left (family_accepts hk hm)]

theorem family_bill (hk : 5 ≤ k) {b : ℕ} (hm : k+2*b ≤ m) :
    spent k m (raw k m b) = (raw k m b).length*k^2 +
      Product.Dyadic.degreeAdditions (Product.ofShape (Entrance.shape hk hm) (Equiv.refl _)) := by
  have e := (validate_iff_validInput ..).mpr (Entrance.valid hk hm)
  simp only [spent,e,ite_eq_right (show ¬reflect k m by unfold reflect; omega)]
  rw [coreCharge]
  split
  next _ he => rw [e] at he; contradiction
  rw [ite_eq_left (family_accepts hk hm),tests,ite_eq_left (by omega)]

/-- Uniform after any successful forward test. In particular this
does not depend on a count of scanned meeting candidates. -/
theorem clear_bound {l : Partitions} (v : ValidInput k m l) (run : accepts k m l = true) :
    spent k m l ≤ l.length*k^2 + (l.length-2) * (Joint.scale k * (k+m+1)^(k-1)) := by
  have e := (validate_iff_validInput ..).mpr v
  have side : 3 ≤ k ∧ k ≤ m := of_decide_eq_true ((Bool.and_eq_true _ _).mp run).1
  simp only [spent,e,ite_eq_right (show ¬reflect k m by unfold reflect; omega)]
  rw [coreCharge]
  split
  next _ he => rw [e] at he; contradiction
  rw [ite_eq_left run,tests,ite_eq_left side]
  apply Nat.add_le_add_left
  have s := ((validInput_iff ..).mp v).2
  have h := Product.Dyadic.degree_grade (Product.ofShape s (Equiv.refl _)) le_rfl le_rfl
  rw [show (Product.ofShape s (Equiv.refl _)).length = l.length from List.length_ofFn] at h
  exact h

end Screen
end ThreePlane.Compute.LR.Complexity
