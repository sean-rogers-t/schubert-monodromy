import ThreeGlobal.ExchangeComplexitySeparationPower

/-! An input with a failed trial at two. The log counts only right
bucket entries when left support is nonempty. At center three there
would be 112 entries without that guard. -/

namespace CostSeparationControls

open ThreePlane.Compute ThreePlane.Compute.LR ThreePlane.Profile ThreePlane.Pair

example :
    let v := Separation.witnessed (k := 5) (m := 9) (B := 2) (by decide) (by decide)
    v.2 = Complexity.Joint.solve 5 9 (Entrance.raw 5 9 2) ∧
      v.1.map Prod.fst = [3,2,1,0] ∧ ∃ c, (2,c) ∈ v.1 ∧ 1 ≤ c :=
  Separation.actual (k := 5) (m := 9) (B := 2) (t := 1)
    (by decide) (by decide) (by decide) (by decide)

#print axioms Separation.euler_bound
#print axioms Separation.counted_eq
#print axioms Separation.step_scans
#print axioms Separation.actual
#print axioms Separation.actual_power
#print axioms Separation.no_uniform_exponent

end CostSeparationControls
