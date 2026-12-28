import ThreeGlobal.ExchangeSimplify

namespace PartitionSimplify

open ThreePlane.Exchange.Simplify ThreePlane.Compute

-- Invalid input retains the original diagnostic, before trimming.
example : fast 3 2 [[2,0,0,0],[1],[1],[1],[1]] = .invalid (.height 0 4 3) := by decide
-- A full row and its transpose.
example : step 3 2 [[2],[1],[1],[1],[1]] = .next 2 2 [[],[1],[1],[1],[1]] := by decide
example : step 2 3 [[1,1],[1],[1],[1],[1]] = .next 2 2 [[],[1],[1],[1],[1]] := by decide
example : probe 4 3 2 [[2],[1],[1],[1],[1]] = some (.positive 2 [(2,1)]) := by decide
example : probe 4 2 3 [[1,1],[1],[1],[1],[1]] = some (.positive 2 [(2,1)]) := by decide
-- The three-label obstruction survives all pair tests.
example : oppositeProbe 4 3 [[1,1,1],[1,1,1],[2,2,2]] = none := by decide
example : probe 1 4 3 [[1,1,1],[1,1,1],[2,2,2]] = some .zero := by decide
-- Equality at three labels.
example : step 4 3 [[1],[1],[1],[1,1,1],[1,1,1],[1,1,1]] =
    .next 3 3 [[1],[1],[1],[1,1],[1,1],[1,1]] := by decide
-- Several reductions and two tower levels.
example : fast 4 3 [[1],[1],[2,1,1],[2,2,2]] = .positive 2 [(2,1)] := by decide
example : fast 5 4 [[2,2,2],[2,2],[2,2,2],[2,2]] = .positive 6 [(4,2)] := by decide
example : fast 5 4 [[3,3],[3],[1,1,1,1],[1,1,1],[1],[1],[1],[1]] =
    .positive 4 [(2,1),(2,1)] := by decide
-- Both earlier shortcuts decline this input. The common-line reduction exposes two levels.
def sample := [[3,3],[3],[1,1,1,1],[1,1,1],[1],[1],[1],[1]]
example : ThreePlane.Exchange.Algorithm.Extension.peel 5 4 sample = none := by decide
example : oppositeProbe 5 4 sample = none := by decide
example : probe 3 5 4 sample = some (.positive 4 [(2,1),(2,1)]) := by decide
example : classify 5 4 sample = .positive 4 [(2,1),(2,1)] := by rw [← fast_eq]; decide
-- An unresolved input returns none.
example : probe 7 3 3 (List.replicate 9 [1]) = none := by decide

def test (xs : List (ℕ × ℕ)) :=
  let (k,m,l) := Stretched.encode xs
  (k,m,probe (xs.length+1) k m l)

#eval test [(4,2),(5,2),(8,4)]
#eval test [(8,3),(4,1),(6,3),(3,1),(5,2)]
#eval test [(100,50)]
#print axioms ThreePlane.Exchange.Simplify.Common.Balanced.action
#print axioms ThreePlane.Exchange.Simplify.Common.Balanced.incidence
#print axioms ThreePlane.Exchange.Simplify.Common.Balanced.degree
#print axioms ThreePlane.Exchange.Simplify.Common.obstructed
#print axioms ThreePlane.Exchange.Simplify.Common.maximize_complete
#print axioms ThreePlane.Exchange.Simplify.step_stop
#print axioms ThreePlane.Exchange.Simplify.probe_sound
#print axioms ThreePlane.Exchange.Simplify.accelerate_eq
#print axioms ThreePlane.Exchange.Simplify.fast_eq
#print axioms ThreePlane.Exchange.Simplify.Stretched.roundtrip
#print axioms ThreePlane.Exchange.Simplify.Stretched.accelerates
#print axioms ThreePlane.Exchange.Simplify.Stretched.fast
#print axioms ThreePlane.Exchange.Simplify.built_accelerates
#print axioms ThreePlane.Exchange.Simplify.column_forces_step
#print axioms ThreePlane.Exchange.Simplify.pair_excess

end PartitionSimplify
