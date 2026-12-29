module

public import ThreeGlobal.ExchangeComplexityForecast

/-!
# One ambient exponential for the entire structural charge

Both product supports are charged, including the final bucket scans.
The tensor is built at most once per side of a trial, amortized over
all attempted transitions. The bound includes all emitted successors.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}
open ThreePlane.Exchange.Algorithm.Extension Trace
namespace Joint
open Adaptive (unitFee thin)
open Product.Atlas.Exact (multiplier)

theorem layer_exp (N H : ℕ) : layer N H ≤ 2^N :=
  (layer_le ..).trans (shapes_le_exp ..)

theorem unit_exp (N h : ℕ) : unitFee N h ≤ 2 * (2^N)^3 :=
  (min_le_left ..).trans (fee_le_exp ..)

theorem shared_stage (N H : ℕ) : stageFee .shared N H ≤ 12 * (2^N)^3 := by
  have l := layer_exp N H
  have pos : 0 < (2:ℕ)^N := Nat.two_pow_pos _
  have jobs := Nat.mul_le_mul (Packed.menuBound_exp N H) (shapes_le_exp N H)
  apply (Nat.mul_le_mul jobs
    (show 1 + layer N H + layer N H + layer N H ≤ 4 * 2^N by omega)).trans_eq
  ring

theorem power_cells (N : ℕ) : N+2 ≤ 2 * 2^N := by
  have := Nat.lt_two_pow_self (n := N)
  omega

theorem shared_running (a N : ℕ) :
    running .shared a N ≤ (2 + rounds a * 30) * (2^N)^3 := by
  let H := height a N
  have h : H ≤ N := min_le_left ..
  have choices := (menusAt_exp h).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two h)))
  have arms := Nat.mul_le_mul (power_cells N) choices
  apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (rounds a) (shared_stage N H))
    (Nat.add_le_add (unit_exp N a) (Nat.mul_le_mul_left (rounds a)
      (Nat.mul_le_mul_left 2 (unit_exp N (2*H)))))) (Nat.mul_le_mul_left (rounds a) arms)).trans_eq
  ring

theorem shared_setup (h : H ≤ N) :
    setupFee .shared N H ≤ 6 * multiplier H * (2^N)^3 := by
  apply (setup_cube N H).trans
  have v := Nat.pow_le_pow_right Nat.zero_lt_two h
  apply (Nat.mul_le_mul_left (2 * multiplier H) (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (shapes_le_exp N H) 3))
    (Nat.pow_le_pow_left v 3))).trans_eq
  ring

def expFactor (a N d : ℕ) :=
  2*(d+1) + rounds a * (30*d + 6*multiplier (height a N))

theorem exp_job (a N d : ℕ) : perJob .shared a N d ≤ expFactor a N d * (2^N)^3 := by
  apply max_le
  · have thinBound : thin a N ≤ N+2 := by unfold thin; split <;> omega
    have pw : (2:ℕ)^N ≤ (2^N)^3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.two_pow_pos N) (show 1 ≤ 3 by decide)
    have small := thinBound.trans ((power_cells N).trans (Nat.mul_le_mul_left _ pw))
    apply (Nat.mul_le_mul_left (d+1) small).trans
    rw [← Nat.mul_assoc,Nat.mul_comm (d+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · have both := Nat.add_le_add (Nat.mul_le_mul_left d (shared_running a N))
      (Nat.mul_le_mul_left (rounds a) (shared_setup (show height a N ≤ N from min_le_left ..)))
    apply both.trans
    unfold expFactor
    rw [show 2*(d+1) + rounds a * (30*d + 6*multiplier (height a N)) =
      (2*d + rounds a * (30*d + 6*multiplier (height a N))) + 2 by ring]
    rw [Nat.add_mul (2*d + rounds a * (30*d + 6*multiplier (height a N))) 2]
    apply le_trans _ (Nat.le_add_right _ _)
    exact le_of_eq (by ring)

theorem exponential (k m : ℕ) (l : Partitions) :
    spent k m l ≤ Trace.depth k m l.length * expFactor (min k m) (k+m) l.length *
      8^(k+m) := by
  apply (spent_le ..).trans
  apply (min_le_right ..).trans
  apply (Nat.mul_le_mul_left _ (exp_job ..)).trans_eq
  rw [← Nat.mul_assoc,← pow_mul,Nat.mul_comm (k+m) 3,pow_mul]
  rfl

end Joint
end ThreePlane.Compute.LR.Complexity
