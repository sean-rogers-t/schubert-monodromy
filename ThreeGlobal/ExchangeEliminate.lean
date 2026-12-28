module

public import ThreeGlobal.ExchangeEliminateBinary
public import ThreeGlobal.ExchangeEliminateDegree
public import ThreeGlobal.ExchangeClassifier

/-!
# A fully bounded partition algorithm

No search for a polynomial certificate. The degree cap is calculated
from the normalized-frame equations by successive projections. Use at
most log₂(B²)+1 tests in each distance bin for a degree cap B. This
is a count of decision calls, not a small bound on their sizes.
-/

@[expose] public section
namespace ThreePlane.Compute.Eliminate

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Duality ThreePlane.Exchange.Wreath

variable {ι : Type} [Fintype ι] [Encodable ι] {n k m : ℕ} {a : ι → Fin k → ℕ}

attribute [local instance] ThreePlane.Compute.strictEncodable ThreePlane.Compute.strictDecidable

def threshold (n m : ℕ) (a : ι → Fin k → ℕ) (b c : ℕ) : Bool :=
  decideFormula (pairFormula n m a b c)

private theorem independent {K L E T : Type} [Field K] [CharZero K]
    [Field L] [Field E] [Algebra K L] [Algebra L E]
    {x : T → L} (h : AlgebraicIndependent K x) :
    AlgebraicIndependent ℤ ((algebraMap L E) ∘ x) := by
  have h' : AlgebraicIndependent ℤ x := h.restrictScalars
    (show Function.Injective (algebraMap ℤ K) from Int.cast_injective)
  let f := (algebraMap L E).toIntAlgHom
  exact h'.map (f := f) f.injective.injOn

set_option maxHeartbeats 800000 in
theorem threshold_iff (K : Type) [Field K] [CharZero K] (s : Shape a n m) (b c : ℕ) :
    threshold n m a b c = true ↔ c ≤ pairCount K n m a b := by
  exact (decideFormula_iff _ (independent (E := Generic K ι n)
    (cellVariables_independent K ι n)) (pairFormula n m a b c)).trans
      (pairFormula_iff K s b c)

theorem pair_le (K : Type) [Field K] [CharZero K] (s : Shape a n m) (b : ℕ) :
    pairCount K n m a b ≤ (Normal.ceiling n m a)^2 := by
  by_cases hb : b ≤ k
  · refine le_trans ?_ (Nat.pow_le_pow_left (Normal.degree_le K s) 2)
    rw [← pairCount_sum K s]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hb))
  rw [pairCount_above K _ _ _ (lt_of_not_ge hb)]
  exact Nat.zero_le _

def bins (n m : ℕ) (a : ι → Fin k → ℕ) (b : ℕ) : ℕ × ℕ :=
  binary (threshold n m a b) ((Normal.ceiling n m a)^2)

theorem bins_correct (K : Type) [Field K] [CharZero K] (s : Shape a n m) (b : ℕ) :
    (bins n m a b).1 = pairCount K n m a b ∧
      (bins n m a b).2 ≤ ((Normal.ceiling n m a)^2).log2 + 1 :=
  binary_spec (threshold_iff K s b) (pair_le K s b)

def boundAnswer (n m : ℕ) (a : ι → Fin k → ℕ) : Answer :=
  let B := (Normal.ceiling n m a)^2
  answer (decodePairs k fun b => (binary (threshold n m a b) B).1)

theorem boundAnswer_eq (s : Shape a n m) : boundAnswer n m a = answer (compute s) := by
  change answer (decodePairs k fun b => (bins n m a b).1) = _
  apply congrArg answer
  apply decodePairs_congr
  intro b _
  exact (bins_correct ℚ s b).1.trans (count_eq ℚ s b).symm

/-- All loops in this variant are bounded by explicit data. -/
def classifyBounded (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match validate k m l with
  | some e => .invalid e
  | none => boundAnswer (k+m) m (rows k l)

theorem classifyBounded_eq (k m : ℕ) (l : List (List ℕ)) :
    classifyBounded k m l = classify k m l := by
  rw [classifyBounded]
  split
  next e h => exact ((classify_invalid ..).mpr h).symm
  next h =>
    rw [classify_valid ((validate_iff_validInput ..).mp h)]
    exact boundAnswer_eq _

end ThreePlane.Compute.Eliminate
