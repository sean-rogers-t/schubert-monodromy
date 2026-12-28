import ThreeGlobal.ExchangeCompactSolver
import checks.PartitionConsumer

/-! Independent consumer of the compact algorithm. The tests include
repeated disjunctions whose uncollected products have exponential size. -/

namespace PartitionCompactPoints

open ThreePlane ThreePlane.Compute ThreePlane.Compute.Code
open OrdinarySchubert.Partitions

theorem correct_compact : Correct Scalar.byCompact Answer.invalid Answer.zero Answer.positive := by
  rw [show Scalar.byCompact = Compute.classify from
    funext fun k => funext fun m => funext (Scalar.byCompact_eq k m)]
  exact correct

private def y : Unit → Uni Empty := fun _ => Raw.var (RF.ops Empty) ()
private def x : Term Empty Unit := .var ()
private def f (n : ℤ) : Term Empty Unit := x - .lit n
private def roots (p : QF Empty Unit) := Compact.read Code.Normal.norm y p
private def count (p : QF Empty Unit) := Compact.result (roots p)
private def test : QF Empty Unit := .eq0 (f 1)
private def many (n : ℕ) := (List.replicate n test).foldr QF.or .falsity
private def overlap : QF Empty Unit := .and
  (.eq0 (f 1 * f 2 * f 1 * f 3)) (.ne0 (f 2 * f 3 * f 2))

#guard count (.eq0 (x*x)) == some 1
#guard count (.eq0 (x-x)) == none
#guard count (.ne0 (x-x)) == some 0
#guard count overlap == some 1
#guard count ((QF.eq0 (f 1 * f 2)).or (.eq0 (f 2 * f 3))) == some 3
#guard count ((QF.ne0 (f 1 * f 2)).or (.ne0 (f 2 * f 3))) == none
#guard count (many 64) == some 1
#guard (Compact.equation y (many 64)).length == 2
#guard Scalar.compact (.truth : QF Empty Empty) == some 1
#guard Scalar.compact (.falsity : QF Empty Empty) == some 0
#guard Scalar.byCompact 0 0 [] == .positive 1 []
#guard Scalar.byCompact 2 2 [[1,0,0]] == .invalid (.height 0 3 2)

#print axioms correct_compact
#print axioms Compact.read_short
#print axioms Compact.equation_spec
#print axioms Compact.minimal
#print axioms Code.Normal.length_norm
#print axioms Code.Normal.read_norm
#print axioms Scalar.compact_eq

end PartitionCompactPoints
