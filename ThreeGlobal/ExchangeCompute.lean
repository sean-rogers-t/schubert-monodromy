module

public import ThreeGlobal.ExchangeSolve
public import ThreeGlobal.ExchangePairSystem
import Mathlib.Data.Nat.Find

/-!
# Geometric counts and the monodromy action from the partitions

The search predicate asks for one more ordered pair than the proposed
count. The diagonal bin also computes the degree. No geometric value
is supplied as data, even as a bound on the search.
-/

@[expose] public section
namespace ThreePlane.Compute

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Duality ThreePlane.Exchange.Wreath

variable {ι K : Type} {k n m : ℕ} {a : ι → Fin k → ℕ}

private theorem extend_parameters {K L E T : Type} [Field K] [CharZero K]
    [Field L] [Field E] [Algebra K L] [Algebra L E]
    {x : T → L} (h : AlgebraicIndependent K x) :
    AlgebraicIndependent ℤ ((algebraMap L E) ∘ x) := by
  have h' : AlgebraicIndependent ℤ x := h.restrictScalars
    (show Function.Injective (algebraMap ℤ K) from Int.cast_injective)
  let f := (algebraMap L E).toIntAlgHom
  exact h'.map (f := f) f.injective.injOn

variable [Fintype ι] [Encodable ι]

local instance strictEncodable (ι : Type) [Encodable ι] (n : ℕ) :
    Encodable ↥(strictIndices ι n) :=
  inferInstanceAs (Encodable {t : ι × Fin n × Fin n // t.2.1 < t.2.2})

local instance strictDecidable (ι : Type) [Encodable ι] (n : ℕ) :
    DecidableEq ↥(strictIndices ι n) := Encodable.decidableEqOfEncodable _

def atLeast (n m : ℕ) (a : ι → Fin k → ℕ) (b c : ℕ) : Bool :=
  (pairFormula n m a b c).solve

set_option maxHeartbeats 1200000 in
theorem atLeast_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) (b c : ℕ) :
    atLeast n m a b c = true ↔ c ≤ pairCount K n m a b := by
  exact (QF.solve_iff (pairFormula n m a b c) _ (extend_parameters (E := Generic K ι n)
    (cellVariables_independent K ι n))).trans
    (pairFormula_iff K s b c)

theorem boundary (s : Shape a n m) (b : ℕ) :
    ∃ c, atLeast n m a b (c+1) ≠ true :=
  ⟨pairCount ℚ n m a b, fun h => (Nat.not_succ_le_self _)
    ((atLeast_iff ℚ s b _).mp h)⟩

def count (s : Shape a n m) (b : ℕ) : ℕ := Nat.find (boundary s b)

theorem count_eq (K : Type) [Field K] [CharZero K] (s : Shape a n m) (b : ℕ) :
    count s b = pairCount K n m a b := by
  refine le_antisymm (Nat.find_min' (boundary s b) ?_) ?_
  · exact fun h => Nat.not_succ_le_self _ ((atLeast_iff K s b _).mp h)
  · by_contra! h
    exact Nat.find_spec (boundary s b) ((atLeast_iff K s b _).mpr h)

/-- The unoptimized reference algorithm for a validated input. -/
def compute (s : Shape a n m) : Option (List (ℕ × ℕ)) := decodePairs k (count s)

theorem count_degree (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    count s 0 = genericDegree K n m a := by
  rw [count_eq K s, pairCount_zero]

theorem compute_eq_none (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    compute s = none ↔ genericDegree K n m a = 0 := by
  rw [compute, funext (count_eq K s), decodePairs_eq_none_iff K s]

theorem compute_eq_nil (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    compute s = some [] ↔ genericDegree K n m a = 1 := by
  rw [compute, funext (count_eq K s), decodePairs_eq_nil_iff K s]

theorem compute_eq_some (K : Type) [Field K] [CharZero K] (s : Shape a n m)
    (xs : List (ℕ × ℕ)) : compute s = some xs ↔
      Tower (geometricAction K n m a) xs ∧ Tower (incidenceAction K n m a) xs := by
  rw [compute, funext (count_eq K s), decodePairs_eq_some_iff K s]

end ThreePlane.Compute
