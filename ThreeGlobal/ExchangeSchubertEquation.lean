module

public import ThreeGlobal.ExchangeResolventField
public import ThreeGlobal.ExchangeFrameMotion

/-!
# A univariate equation for the actual Schubert action

Its coefficients use just the original independent flag parameters.
The slope used to select a primitive scalar is a natural number.
-/
@[expose] public section
namespace ThreePlane.Compute.Resolvent

open ThreePlane.Frame ThreePlane.Place ThreePlane.Profile ThreePlane.Bridge
open ThreePlane.Duality ThreePlane.Exchange ThreePlane.Exchange.Wreath
open ThreePlane.Compute.Normal PairSystem

attribute [local instance] ThreePlane.Compute.strictEncodable ThreePlane.Compute.strictDecidable

variable {ι : Type} [Fintype ι] [Encodable ι] {k m n : ℕ} {a : ι → Fin k → ℕ}

def schubert (n m : ℕ) (a : ι → Fin k → ℕ) : Code.Uni ↥(strictIndices ι n) :=
  polynomial (singleModel n m a)

def fromPartitions (k m : ℕ) (l : List (List ℕ)) :
    Except InputError (Code.Uni ↥(strictIndices (Fin l.length) (k+m))) :=
  match validate k m l with
  | some err => .error err
  | none => .ok (schubert (k+m) m (rows k l))

theorem fromPartitions_error (k m : ℕ) (l : List (List ℕ)) (err : InputError) :
    fromPartitions k m l = .error err ↔ classify k m l = .invalid err := by
  rw [classify_invalid,fromPartitions]
  cases validate k m l <;> simp

theorem fromPartitions_ok {l : List (List ℕ)} (h : ValidInput k m l) :
    fromPartitions k m l = .ok (schubert (k+m) m (rows k l)) := by
  rw [fromPartitions,(validate_iff_validInput ..).mpr h]

noncomputable section
variable (K : Type) [Field K] [CharZero K]

theorem over_integers {L T : Type} [Field L] [Algebra K L] {x : T → L}
    (h : AlgebraicIndependent K x) : AlgebraicIndependent ℤ x :=
  h.restrictScalars (show Function.Injective (algebraMap ℤ K) from Int.cast_injective)

def overFlags (n m : ℕ) (a : ι → Fin k → ℕ) : Polynomial (CellField K ι n) :=
  interpret (cellVariables K ι n) (over_integers K (cellVariables_independent K ι n)) (schubert n m a)

def zeros (n m : ℕ) (a : ι → Fin k → ℕ) : Set (Generic K ι n) :=
  values (Generic K ι n) (overFlags K n m a)

abbrev coords (ι : Type) [Fintype ι] (n : ℕ) :=
  algebraMap (CellField K ι n) (Generic K ι n) ∘ cellVariables K ι n

def scalar (n m : ℕ) (a : ι → Fin k → ℕ) (y : Coords n k → Generic K ι n) : Generic K ι n :=
  Term.eval (coords K ι n) y (Separate.linear (slope (singleModel n m a)))

theorem overFlags_spec (s : Shape a n m) :
    overFlags K n m a ≠ 0 ∧ (overFlags K n m a).natDegree = genericDegree K n m a ∧
    slope (singleModel n m a) ∈ Separate.trials (Coords n k) (genericDegree K n m a) ∧
    Set.BijOn (scalar K n m a) {y | QF.Holds (coords K ι n) y (singleModel n m a)}
      (zeros K n m a) := by
  have h := representation (cellVariables K ι n) (over_integers K (cellVariables_independent K ι n))
    (singleModel n m a) (singleModel_finite K s)
  have card := (Nat.card_coe_set_eq {y | QF.Holds (coords K ι n) y (singleModel n m a)}).symm.trans
    (singleModel_card K s)
  exact ⟨h.1,h.2.1.trans card,by rw [← card]; exact h.2.2.1,h.2.2.2⟩

theorem code_size (s : Shape a n m) :
    Code.deg (schubert n m a) = genericDegree K n m a ∧
    (schubert n m a).length ≤ genericDegree K n m a + 1 := by
  have h := (interpret_deg (cellVariables K ι n) (over_integers K (cellVariables_independent K ι n)) (schubert n m a)).symm.trans
    (overFlags_spec K s).2.1
  exact ⟨h,by rw [← h]; exact polynomial_length _⟩

def rootEquiv (s : Shape a n m) : Tuple K n m a ≃ ↥(zeros K n m a) :=
  Set.BijOn.equiv (scalar K n m a) (overFlags_spec K s).2.2.2

theorem rootEquiv_apply (s : Shape a n m) (y : Tuple K n m a) :
    (rootEquiv K s y).val = scalar K n m a y.val := rfl

theorem equivariant (s : Shape a n m)
    (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) (y : Tuple K n m a) :
    (rootEquiv K s (tupleAction K n m a σ y)).val = σ (rootEquiv K s y).val := by
  simp only [rootEquiv_apply,tupleAction_apply,scalar,Separate.eval_linear,
    Function.comp_apply,map_sum,map_mul,map_pow,map_natCast]

def rootAction (s : Shape a n m) :=
  scalarAction K n m a (rootEquiv K s)

theorem moves (s : Shape a n m)
    (σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n) (z : ↥(zeros K n m a)) :
    (rootAction K s σ z).val = σ z.val :=
  scalarAction_apply K _ (equivariant K s) σ z

theorem geometric (s : Shape a n m) :
    SameAction (geometricAction K n m a) (rootAction K s)
      ((tupleEquiv K s).symm.trans (rootEquiv K s)) :=
  same_of_scalar K s _ (moves K s) _ (equivariant K s)

theorem incidence (s : Shape a n m) :
    SameAction (incidenceAction K n m a) (rootAction K s)
      ((fieldLifts (generic_rows K n m a) s.size).trans
        ((tupleEquiv K s).symm.trans (rootEquiv K s))) :=
  same_incidence_of_scalar K s _ (moves K s) _ (equivariant K s)

theorem roots_card (s : Shape a n m) :
    Nat.card ↥(zeros K n m a) = (overFlags K n m a).natDegree :=
  (Nat.card_congr (rootEquiv K s).symm).trans
    ((singleModel_card K s).trans (overFlags_spec K s).2.1.symm)

end

end ThreePlane.Compute.Resolvent
