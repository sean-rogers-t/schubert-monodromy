module

public import ThreeGlobal.ExchangeCut
public import ThreeGlobal.ExchangeScalarOnce

/-!
# Count constructible loci, with explicit detection of infinity

Use one generic scalar and a signed univariate root set. Algebraic
multiplicity never contributes extra points. The output is none
precisely for infinite sets.
-/

@[expose] public section
namespace ThreePlane.Compute.Scalar

open Code QF Separate

variable {T σ E : Type} [Field E] [IsAlgClosed E] [CharZero E]
    [DecidableEq T] [Fintype σ] [Encodable σ] [DecidableEq σ]

def cardinality (p : QF T σ) : Option ℕ :=
  (Cut.read line (eliminate genericLinear (enlarge p))).result

theorem cardinality_eq (x : T → E) (hx : AlgebraicIndependent ℤ x) (p : QF T σ) :
    cardinality p = size {w | Holds x w p} := by
  obtain ⟨L,_,_,_,_,e⟩ := size_generic x hx p
  exact (Cut.read_result L _ _).trans e

theorem cardinality_none (x : T → E) (hx : AlgebraicIndependent ℤ x) (p : QF T σ) :
    cardinality p = none ↔ {w | Holds x w p}.Infinite := by
  rw [cardinality_eq x hx,size]
  split
  next h => exact iff_of_false (by simp) (fun bad => bad h)
  next h => exact iff_of_true rfl h

theorem cardinality_some (x : T → E) (hx : AlgebraicIndependent ℤ x) (p : QF T σ) (c : ℕ) :
    cardinality p = some c ↔
      {w | Holds x w p}.Finite ∧ Nat.card {w // Holds x w p} = c := by
  rw [cardinality_eq x hx,size]
  change _ ↔ _ ∧ Nat.card ↥{w | Holds x w p} = _
  rw [Nat.card_coe_set_eq]
  split
  next h => simp [h]
  next h => simp [h]

theorem cardinality_finite (x : T → E) (hx : AlgebraicIndependent ℤ x) (p : QF T σ)
    (fin : {w | Holds x w p}.Finite) : cardinality p = some (genericCount p) :=
  (cardinality_some x hx p _).mpr ⟨fin,(genericCount_eq x hx p fin).symm⟩

end ThreePlane.Compute.Scalar
