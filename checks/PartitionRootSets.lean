import ThreeGlobal.ExchangeRootSets
import checks.PartitionConsumer

/-! A consumer of the decision procedure and its Schubert specialization. -/

namespace PartitionRootSets

open ThreePlane ThreePlane.Compute ThreePlane.Compute.Scalar
open OrdinarySchubert.Partitions

theorem correct_root_sets :
    Correct byRootSets Answer.invalid Answer.zero Answer.positive := by
  rw [show byRootSets = Compute.classify from
    funext fun k => funext fun m => funext (byRootSets_eq k m)]
  exact correct

/-- Statements with no algebraic parameters specialize to the
geometry over any algebraically closed characteristic-zero field. -/
theorem detect (E σ : Type) [Field E] [IsAlgClosed E] [CharZero E]
    [Fintype σ] [Encodable σ] [DecidableEq σ] (p : QF Empty σ) :
    (cardinality p = none ↔ {w : σ → E | QF.Holds Empty.elim w p}.Infinite) ∧
    (∀ n, cardinality p = some n ↔
      {w : σ → E | QF.Holds Empty.elim w p}.Finite ∧
        Nat.card {w : σ → E // QF.Holds Empty.elim w p} = n) := by
  have h : AlgebraicIndependent ℤ (Empty.elim : Empty → E) :=
    algebraicIndependent_empty_type_iff.mpr Int.cast_injective
  exact ⟨cardinality_none _ h p,cardinality_some _ h p⟩

private def y : Unit → Code.Uni Empty := fun _ => Raw.var (RF.ops Empty) ()
private def x : Term Empty Unit := .var ()
private def cut (p : QF Empty Unit) := (Code.Cut.read y p).result
private def repeated := QF.eq0 (x*x)
#guard cut repeated == some 1
#guard cut ((QF.eq0 x).or (.eq0 x)) == some 1
#guard cut ((QF.ne0 x).and (.ne0 x)) == none
#guard cut ((QF.ne0 x).and (.eq0 x)) == some 0
#guard cut (.eq0 (x-x)) == none
#guard cut (.ne0 (x-x)) == some 0
#guard cardinality (.truth : QF Empty Empty) == some 1
#guard cardinality (.falsity : QF Empty Empty) == some 0
#guard byRootSets 0 0 [] == .positive 1 []
#guard byRootSets 1 2 [[1,0]] == .invalid (.height 0 2 1)

#print axioms correct_root_sets
#print axioms detect
#print axioms Scalar.cardinality_some
#print axioms Scalar.cardinality_none
#print axioms Code.removeRoots_iff
#print axioms Scalar.rootBin_eq

end PartitionRootSets
