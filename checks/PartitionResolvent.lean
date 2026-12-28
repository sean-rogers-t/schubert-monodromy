import ThreeGlobal.ExchangeResolventAction
import checks.PartitionPolynomial

/-! Independent executable tests of projection and degree. The
kernel proof of correctness does not depend on the interpreter. -/

namespace PartitionResolvent

open ThreePlane ThreePlane.Compute

private def x : Term Empty Unit := .var ()
private def test : QF Empty Unit := .eq0 (x-1)
private def redundant (n : ℕ) := (List.replicate n test).foldr QF.or (.eq0 x)
private def quad : QF Empty Unit := .eq0 (x*x-1)

#guard Scalar.compact (.truth : QF Empty Unit) == none
#guard Scalar.compact (.falsity : QF Empty Unit) == some 0
#guard Scalar.compact test == some 1
#guard Code.deg (Resolvent.polynomial test) == 1
#guard Scalar.compact quad == some 2
#guard Code.deg (Resolvent.polynomial quad) == 2
#guard Scalar.compact (redundant 12) == some 2
#guard (Resolvent.polynomial (redundant 12)).length == 2
#guard match Resolvent.fromPartitions 0 0 [] with
       | .ok q => Code.deg q == 1
       | .error _ => false
#guard match Resolvent.fromPartitions 2 2 [[3]] with
       | .error e => e == .width 0 0 3 2
       | .ok _ => false

#print axioms Resolvent.overFlags_spec
#print axioms Resolvent.code_size
#print axioms Resolvent.geometric
#print axioms Resolvent.incidence
#print axioms Resolvent.moves
#print axioms Resolvent.irreducible
#print axioms Resolvent.positive
#print axioms Resolvent.zero

end PartitionResolvent
