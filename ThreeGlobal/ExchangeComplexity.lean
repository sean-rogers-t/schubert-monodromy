module

public import ThreeGlobal.ExchangeComplexitySavingRaw
public import ThreeGlobal.ExchangeComplexitySpeed
public import ThreeGlobal.ExchangeComplexityMarkDP
public import ThreeGlobal.ExchangeComplexityPower
public import ThreeGlobal.ExchangeComplexityRadiusDegree

/-!
# Structural complexity of LR monodromy

Use `ThreePlane.Compute.LR.Complexity.Screen.solve` for the executable
dispatcher and `Screen.positive` for the exact geometric specification.
`Screen.spent` is its structural charge, including a conservative budget
for skipped trials. See `Screen.bounds` for the two simultaneous estimates.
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

/-- Valid on all raw inputs. In particular the smaller of the two
bounds is available without an assumption on the monodromy group. -/
theorem bounds (k m : ℕ) (l : Partitions) :
    let N := k + m
    let a := min k m
    let d := l.length
    spent k m l ≤ min (Trace.depth k m d * expFactor a N d * 8^N)
      ((d+1) * fixedFactor a * (N+1)^exponent a) :=
  le_min (exponential ..) (fixed ..)

end Joint

namespace Screen
open Joint (expFactor exponent fixedFactor exp_job direct_job)

/-- Raw partition lists, including the cost of the sorted row test.
The direct and shared estimates hold simultaneously. -/
theorem bounds (k m : ℕ) (l : Partitions) :
    let N := k + m
    let a := min k m
    let d := l.length
    spent k m l ≤ d*a^2 + min (Trace.depth k m d * expFactor a N d * 8^N)
      ((d+1) * fixedFactor a * (N+1)^exponent a) := by
  apply (bound ..).trans
  apply Nat.add_le_add_left
  apply le_min
  · apply (min_le_right ..).trans
    apply (Nat.mul_le_mul_left _ (exp_job ..)).trans_eq
    rw [← Nat.mul_assoc,← pow_mul,Nat.mul_comm (k+m) 3,pow_mul]
    rfl
  · apply (min_le_left ..).trans
    have t : Trace.depth k m l.length ≤ min k m / 2 + 1 :=
      Nat.add_le_add_right (min_le_left ..) 1
    apply (Nat.mul_le_mul t (direct_job ..)).trans_eq
    unfold fixedFactor
    ring

end Screen
end ThreePlane.Compute.LR.Complexity
