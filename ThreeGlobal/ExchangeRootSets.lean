module

public import ThreeGlobal.ExchangePartitionMonodromy
public import ThreeGlobal.ExchangeCardinality

/-!
# Partition solver based on signed sets of roots

The algebraic algorithm distinguishes an infinite locus from the
empty set. For validated ordinary Schubert problems every ordered-pair
locus is finite, so the default at infinity is unreachable.
-/

@[expose] public section
namespace ThreePlane.Compute.Scalar

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge ThreePlane.Place
open ThreePlane.Duality ThreePlane.Exchange.Wreath

variable {ι : Type} [Fintype ι] [Encodable ι] {n k m : ℕ} {a : ι → Fin k → ℕ}
attribute [local instance] ThreePlane.Compute.strictEncodable ThreePlane.Compute.strictDecidable

def rootBin (n m : ℕ) (a : ι → Fin k → ℕ) (b : ℕ) : Option ℕ :=
  cardinality (Normal.pairModel n m a b)

def rootDegree (n m : ℕ) (a : ι → Fin k → ℕ) : Option ℕ :=
  cardinality (Normal.singleModel n m a)

private theorem independent {K L E T : Type} [Field K] [CharZero K]
    [Field L] [Field E] [Algebra K L] [Algebra L E]
    {x : T → L} (h : AlgebraicIndependent K x) :
    AlgebraicIndependent ℤ ((algebraMap L E) ∘ x) := by
  have h' : AlgebraicIndependent ℤ x := h.restrictScalars
    (show Function.Injective (algebraMap ℤ K) from Int.cast_injective)
  let f := (algebraMap L E).toIntAlgHom
  exact h'.map (f := f) f.injective.injOn

theorem rootBin_eq (K : Type) [Field K] [CharZero K] (s : Shape a n m) (b : ℕ) :
    rootBin n m a b = some (pairCount K n m a b) :=
  (cardinality_some _ (independent (E := Generic K ι n) (cellVariables_independent K ι n))
    _ _).mpr ⟨Normal.pairModel_finite K s b,Normal.pairModel_card K s b⟩

theorem rootDegree_eq (K : Type) [Field K] [CharZero K] (s : Shape a n m) :
    rootDegree n m a = some (genericDegree K n m a) :=
  (cardinality_some _ (independent (E := Generic K ι n) (cellVariables_independent K ι n))
    _ _).mpr ⟨Normal.singleModel_finite K s,Normal.singleModel_card K s⟩

def rootAnswer (n m : ℕ) (a : ι → Fin k → ℕ) : Answer :=
  answer (decodePairs k fun b => (rootBin n m a b).getD 0)

theorem rootAnswer_eq (s : Shape a n m) : rootAnswer n m a = answer (compute s) := by
  apply congrArg answer
  apply decodePairs_congr
  intro b _
  rw [rootBin_eq ℚ s,Option.getD_some,Compute.count_eq ℚ s]

def byRootSets (k m : ℕ) (l : List (List ℕ)) : Answer :=
  match validate k m l with
  | some e => .invalid e
  | none => rootAnswer (k+m) m (rows k l)

theorem byRootSets_eq (k m : ℕ) (l : List (List ℕ)) :
    byRootSets k m l = classify k m l := by
  rw [byRootSets]
  split
  next e h => exact ((classify_invalid ..).mpr h).symm
  next h =>
    rw [classify_valid ((validate_iff_validInput ..).mp h)]
    exact rootAnswer_eq _

end ThreePlane.Compute.Scalar
