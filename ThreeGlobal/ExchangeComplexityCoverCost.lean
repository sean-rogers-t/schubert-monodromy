module

public import ThreeGlobal.ExchangeComplexityCoverPath
public import ThreeGlobal.ExchangeComplexityJoint

/-!
# A per-problem complexity bound including partial row exclusions

The estimate applies to either route on the actual job reaching the
general solver. The rank and the number of stages both depend on the
initial row data and the LR degree.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}

namespace Joint

open Adaptive (unitFee)
open Separation (limit ceiling)

/-- A certificate evaluated after the top degree has been obtained. -/
def certificate (route : Route) (k n d t : ℕ) :=
  let H := ceiling k n d t
  t * (d * stageFee route n H + setupFee route n H) +
    (d * unitFee n k + t * (2 * (d * unitFee n (2*H)))) +
    t * (d * ((n+2) * menusAt n H))

variable [Fintype ι] [Encodable ι] [DecidableEq ι]

theorem charge_windows (prices : Separation.Prices) (cuts : List (ι → Fin k)) (route : Route) (s : Shape p n m) (e : Fin d ≃ ι) :
    charge route s e ≤ certificate route k n d
      (limit prices cuts p m d (Product.degree (Product.ofShape s e))) := by
  obtain ⟨len,rk⟩ := Separation.trace_windows prices cuts s e
  unfold certificate charge
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · rw [Packed.trace_eq]
      apply le_trans _ (Nat.mul_le_mul_right _ len)
      apply items_bound
      intro x hx
      obtain ⟨o,_,many,_⟩ := trace_bound s e hx
      exact expense_bound route e o many (rk x hx) le_rfl le_rfl
    rw [Adaptive.degreeBill,Adaptive.path_eq]
    apply Nat.add_le_add (Adaptive.top_le s e le_rfl le_rfl le_rfl)
    apply le_trans _ (Nat.mul_le_mul_right _ len)
    apply items_bound
    intro x hx
    exact Adaptive.neighbors e (trace_bound s e hx).2.1 (rk x hx) le_rfl le_rfl
  apply le_trans _ (Nat.mul_le_mul_right _ len)
  apply items_bound
  intro x hx
  apply le_trans _ (Nat.mul_le_mul_right _ (show (DP.labels e).length ≤ d by
    rw [show (DP.labels e).length = d from List.length_ofFn]))
  apply items_bound
  intro i _
  obtain ⟨o,_,many,_⟩ := trace_bound s e hx
  exact local_at e o many (rk x hx) i

end Joint
end ThreePlane.Compute.LR.Complexity
