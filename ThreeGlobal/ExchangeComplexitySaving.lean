module

public import ThreeGlobal.ExchangeComplexitySavingBound

/-! The distinct-row obstruction for the actual meeting feasibility predicate. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation.Saving

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge
open ThreePlane.Exchange.Wreath ThreePlane.Place

variable {ι : Type} {k m n a d : ℕ} {p : ι → Fin k → ℕ} {z : VectorZ ι n}

variable [Fintype ι]

def Reject (p : ι → Fin k → ℕ) (m a : ℕ) : Prop := total p a < a * (m+a-k)

instance (p : ι → Fin k → ℕ) (m a : ℕ) : Decidable (Reject p m a) := by
  unfold Reject
  infer_instance

private theorem valid {v : VectorZ ι n} {e : Fin d ≃ ι}
    (h : Inside.fitsWith e v z = true) : Inside.Valid v z := by
  rw [Inside.fitsWith] at h
  split at h
  · assumption
  contradiction

theorem possible (s : Shape p n m) {e : Fin d ≃ ι}
    (hit : (DP.meetings (ranks (heights s) k)).Feasible e z)
    (cen : z none = a) : ¬Reject p m a := by
  let r := ranks (heights s) k
  change euler z (dims ι n - (r+r-z)) = 0 ∧
    Inside.fitsWith e r z = true ∧ Inside.fitsWith e (dims ι n-r) (r-z) = true at hit
  have b := (euler_saving s (valid hit.2.1) (valid hit.2.2).2 cen).trans_eq hit.1
  unfold Reject
  by_cases large : k ≤ m+a
  · have eq : (m : ℤ) - k + a = ↑(m+a-k) := by omega
    rw [eq] at b
    exact not_lt_of_ge (by exact_mod_cast (sub_nonpos.mp b))
  rw [Nat.sub_eq_zero_of_le (by omega),mul_zero]
  exact Nat.not_lt_zero _

end ThreePlane.Compute.LR.Separation.Saving
