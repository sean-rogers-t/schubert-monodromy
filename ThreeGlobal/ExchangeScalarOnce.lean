module

public import ThreeGlobal.ExchangeScalarGeneric
public import ThreeGlobal.ExchangeScalarPairs

/-!
# Monodromy from a single scalar observable per distance bin

Two n by k frames, a scalar coordinate and one extra transcendental
parameter suffice for each bin. The classifier does not construct a
list of solutions, a candidate group, or a prior numerical degree.
-/

@[expose] public section
namespace ThreePlane.Compute.Scalar

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Duality ThreePlane.Exchange.Wreath

variable {ι : Type} [Fintype ι] [Encodable ι] {n k m : ℕ} {a : ι → Fin k → ℕ}

attribute [local instance] ThreePlane.Compute.strictEncodable ThreePlane.Compute.strictDecidable

theorem same_count {T σ E : Type} [Field E] [IsAlgClosed E] [CharZero E]
    [DecidableEq T] [Fintype σ] [Encodable σ] [DecidableEq σ]
    (x : T → E) (hx : AlgebraicIndependent ℤ x) (p : QF T σ)
    (fin : {w | QF.Holds x w p}.Finite) : genericCount p = count p :=
  (genericCount_eq x hx p fin).trans (count_eq x hx p fin).symm

private theorem extension_independent {K L E T : Type} [Field K] [CharZero K]
    [Field L] [Field E] [Algebra K L] [Algebra L E]
    {x : T → L} (h : AlgebraicIndependent K x) :
    AlgebraicIndependent ℤ ((algebraMap L E) ∘ x) := by
  have h' : AlgebraicIndependent ℤ x := h.restrictScalars
    (show Function.Injective (algebraMap ℤ K) from Int.cast_injective)
  let f := (algebraMap L E).toIntAlgHom
  exact h'.map (f := f) f.injective.injOn

def cellCount (n m : ℕ) (a : ι → Fin k → ℕ) : ℕ :=
  genericCount (Normal.singleModel n m a)

def binCount (n m : ℕ) (a : ι → Fin k → ℕ) (b : ℕ) : ℕ :=
  genericCount (Normal.pairModel n m a b)

set_option maxHeartbeats 1000000 in
theorem cellCount_eq (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    cellCount n m a = genericDegree K n m a :=
  (same_count _ (extension_independent (E := Generic K ι n) (cellVariables_independent K ι n)) _ (Normal.singleModel_finite K s)).trans
    (degree_correct K s)

set_option maxHeartbeats 1000000 in
theorem binCount_eq (K : Type) [Field K] [CharZero K] (s : Shape a n m) (b : ℕ) :
    binCount n m a b = pairCount K n m a b :=
  (same_count _ (extension_independent (E := Generic K ι n) (cellVariables_independent K ι n)) _ (Normal.pairModel_finite K s b)).trans
    (pairs_correct K s b)

def solveOnce (n m : ℕ) (a : ι → Fin k → ℕ) : Answer :=
  answer (decodePairs k (binCount n m a))

theorem solveOnce_eq (s : Shape a n m) : solveOnce n m a = answer (compute s) := by
  apply congrArg answer
  apply decodePairs_congr
  intro b _
  exact (binCount_eq ℚ s b).trans (Compute.count_eq ℚ s b).symm

def byScalar (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match validate k m l with
  | some e => .invalid e
  | none => solveOnce (k+m) m (rows k l)

theorem byScalar_eq (k m : ℕ) (l : List (List ℕ)) :
    byScalar k m l = classify k m l := by
  rw [byScalar]
  split
  next e h => exact ((classify_invalid ..).mpr h).symm
  next h =>
    rw [classify_valid ((validate_iff_validInput ..).mp h)]
    exact solveOnce_eq _

end ThreePlane.Compute.Scalar
