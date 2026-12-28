import ThreeGlobal.ExchangePartitionMonodromy
import checks.PartitionConsumer

/-! Two independent observation schemes and a literal scalar test. -/

namespace PartitionScalar

open ThreePlane ThreePlane.Compute ThreePlane.Compute.Scalar
open OrdinarySchubert.Partitions

theorem byProjection_correct :
    Correct byProjection Answer.invalid Answer.zero Answer.positive := by
  rw [show byProjection = Compute.classify from
    funext fun k => funext fun m => funext (byProjection_eq k m)]
  exact correct

theorem byScalar_correct :
    Correct byScalar Answer.invalid Answer.zero Answer.positive := by
  rw [show byScalar = Compute.classify from
    funext fun k => funext fun m => funext (byScalar_eq k m)]
  exact correct

theorem compare (k m : ℕ) (l : List (List ℕ)) :
    byScalar k m l = byProjection k m l := by
  rw [byScalar_eq,byProjection_eq]

-- Test the univariate evaluator independently of the multivariate projection.
private def y : Unit → Code.Uni Empty := fun _ => Raw.var (RF.ops Empty) ()
private def x : Term Empty Unit := .var ()
private def z : QF Empty Unit := .eq0 (x*x)
#guard countLine y z == 1
#guard countLine y ((QF.eq0 x).or (.eq0 x)) == 1
#guard countLine y ((QF.eq0 x).and (.ne0 x)) == 0
#guard genericCount (.truth : QF Empty Empty) == 1
#guard genericCount (.falsity : QF Empty Empty) == 0
#guard byScalar 0 0 [] == .positive 1 []
#guard byProjection 0 0 [] == .positive 1 []
#guard byScalar 0 1 [[],[],[]] == .positive 1 []
#guard byScalar 4 4 [[2,3]] == .invalid (.increase 0 0 1 2 3)

#print axioms byProjection_correct
#print axioms byScalar_correct
#print axioms Scalar.count_eq
#print axioms Scalar.genericCount_eq
#print axioms cellCount_eq
#print axioms binCount_eq
#print axioms Code.rootCount_eq
#print axioms Compute.Normal.pairModelEquiv
#print axioms stable

end PartitionScalar
