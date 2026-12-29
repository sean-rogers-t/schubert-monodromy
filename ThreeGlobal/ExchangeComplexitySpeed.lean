module

public import ThreeGlobal.ExchangeComplexityScreenCost
public import ThreeGlobal.ExchangeComplexitySeparationPower

/-!
# A polynomial separation on the same input lists

The first solver's lower bound uses only the instrumented, guarded
right bucket tests at center two of the initial meeting. On those same
inputs the screen succeeds before any meeting computation.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}
namespace Screen
open Product.Atlas.Family (multiplier stretch exampleList widthOf linear_size)
open Separation (atTwo witnessed)

def constant (k : ℕ) := (k^2 + Joint.scale k) * multiplier k ^ k

theorem clear_volume {l : List (List ℕ)} (v : ValidInput k m l) (run : accepts k m l = true) :
    spent k m l ≤ (k^2 + Joint.scale k) * Product.Atlas.Family.volume k m l ^ k := by
  have side : 3 ≤ k ∧ k ≤ m := of_decide_eq_true ((Bool.and_eq_true _ _).mp run).1
  have big : k+m+1 ≤ Product.Atlas.Family.volume k m l := by unfold Product.Atlas.Family.volume; omega
  have lab : l.length ≤ Product.Atlas.Family.volume k m l := by unfold Product.Atlas.Family.volume; omega
  have one : 1 ≤ Product.Atlas.Family.volume k m l ^ (k-1) := Nat.one_le_pow _ _ (by omega)
  have left := Nat.mul_le_mul lab (Nat.mul_le_mul_left (k^2) one)
  rw [Nat.mul_one] at left
  have right := Nat.mul_le_mul ((Nat.sub_le l.length 2).trans lab)
    (Nat.mul_le_mul_left (Joint.scale k) (Nat.pow_le_pow_left big (k-1)))
  apply (clear_bound v run).trans
  apply (Nat.add_le_add left right).trans_eq
  have rem : k-1+1 = k := by omega
  have eq : Product.Atlas.Family.volume k m l ^ (k-1) * Product.Atlas.Family.volume k m l = Product.Atlas.Family.volume k m l ^ k := by
    rw [← pow_succ,rem]
  rw [← eq]
  ring

set_option maxHeartbeats 800000 in
theorem speed (hk : 5 ≤ k) (pos : 0 < n) :
    let m := widthOf k n
    let b := 2*stretch k n
    let l := exampleList k n
    let previous := witnessed (B := b) (m := m) hk le_rfl
    ValidInput k m l ∧
    previous.2 = solve k m l ∧
    n^(2*k-5) ≤ atTwo previous.1 ∧
    spent k m l ≤ constant k * n^k ∧
    n^(k-5) * spent k m l ≤ constant k * atTwo previous.1 := by
  have big := Separation.actual_power hk pos
  have v : ValidInput k (widthOf k n) (exampleList k n) := Entrance.valid hk le_rfl
  have small : spent k (widthOf k n) (exampleList k n) ≤ constant k * n^k := by
    apply (clear_volume v (family_accepts hk le_rfl)).trans
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (linear_size hk pos) k)).trans_eq
    rw [constant,mul_pow,Nat.mul_assoc]
  refine ⟨v,?_,big,small,?_⟩
  · exact (Separation.witnessed_snd (B := 2*stretch k n) (m := widthOf k n) hk le_rfl).trans
      ((Joint.solve_eq ..).trans (solve_eq k (widthOf k n) (exampleList k n)).symm)
  apply (Nat.mul_le_mul_left (n^(k-5)) small).trans
  apply le_trans _ (Nat.mul_le_mul_left _ big)
  rw [Nat.mul_left_comm,← pow_add,show k-5+k=2*k-5 by omega]

end Screen
end ThreePlane.Compute.LR.Complexity
