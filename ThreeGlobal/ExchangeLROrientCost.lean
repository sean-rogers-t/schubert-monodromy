module

public import ThreeGlobal.ExchangeLRAnswer
public import ThreeGlobal.ExchangeLREnvelope
public import ThreeGlobal.ExchangeLRTraceLimit

/-! Arithmetic charge of the shorter-side LR solver. -/

@[expose] public section
namespace ThreePlane.Compute.LR

open ThreePlane.Exchange

variable {k m : ℕ} {l : List (List ℕ)}

/-- A diagnostic for the standalone DP on validated input. This is
independent of the field and does not occur in the solver. -/
noncomputable def dpCharge (k m : ℕ) (l : List (List ℕ)) :=
  match h : validate k m l with
  | some _ => 0
  | none => Fast.Cost.charge ((validate_eq_none_iff ..).mp h).2 (Equiv.refl _)

theorem dpCharge_le (k m : ℕ) (l : List (List ℕ)) :
    dpCharge k m l ≤ Fast.Cost.polynomial k (k+m) l.length := by
  rw [dpCharge]
  split
  · exact Nat.zero_le _
  exact Fast.Cost.charge_le _ (Equiv.refl _)

/-- Sum of the charges for the actual chosen orientation. Rejecting a
malformed input does not invoke the DP. -/
noncomputable def orientCharge (k m : ℕ) (l : List (List ℕ)) :=
  match validate k m l with
  | some _ => 0
  | none =>
    if m < k then dpCharge m k (Simplify.dual k m l)
    else dpCharge k m l

theorem orientCharge_le (k m : ℕ) (l : List (List ℕ)) :
    orientCharge k m l ≤ Fast.Cost.polynomial (min k m) (k+m) l.length := by
  rw [orientCharge]
  split
  · exact Nat.zero_le _
  split
  next h =>
    have u := dpCharge_le m k (Simplify.dual k m l)
    have len : (Simplify.dual k m l).length = l.length := by
      rw [Simplify.dual,Simplify.write,List.length_map,List.length_ofFn]
    rw [len,Nat.add_comm m k] at u
    rwa [min_eq_right h.le]
  next h => rw [min_eq_left (by omega)]; exact dpCharge_le ..

/-- Standalone shorter-side solver and the public solver agree on every
raw input. The bound is on the indicated counters of the standalone route,
without the extra preliminary simplifications of the public dispatcher. -/
theorem bounded_core (k m : ℕ) (l : List (List ℕ)) :
    algorithm k m l = orient k m l ∧
    orientCharge k m l ≤ Fast.Cost.polynomial (min k m) (k+m) l.length :=
  ⟨(algorithm_eq ..).trans (orient_eq ..).symm,orientCharge_le ..⟩

end ThreePlane.Compute.LR
