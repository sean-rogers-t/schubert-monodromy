import Schubert.BGenFinal

/-!
Two actual general pencils through the same type of input on Gr(3,5).
Copy this file to the built project root and run
  lake env lean PencilExample.lean
Indices start at zero. The tuples give (degree, genus, distinct branch values).
-/

namespace PencilExample
open Schubert

def data : Fin 5 → ℕ := ![2, 1, 1, 1, 1]

#eval BEval.evaluate 3 2 data 0
#eval BEval.evaluate 3 2 data 1

/-- The evaluator gives the invariants of the actual curve, with the
stationary inputs chosen generally before the flag of the moving slot. -/
theorem actual (i : Fin 5) :
    let ans := BEval.evaluate 3 2 data i
    BGen.InOrder (α := Fin 3) (β := Fin 2) (a := data)
      i ans.1 ans.2.1.toNat ans.2.2.toNat := by
  have total : ∑ j, data j = 3 * 2 := by
    simp [data, Fin.sum_univ_succ]
  obtain ⟨d, g, b, eq, _, _, _, _, _, _, order, _⟩ :=
    Special.one_input_evaluate 3 2 5 data (by decide) (by decide)
      (by decide) (by decide) total i
  simp only [eq, Int.toNat_natCast]
  exact order

set_option maxHeartbeats 1500000 in
theorem moveLine :
    BGen.InOrder (α := Fin 3) (β := Fin 2) (a := data) 0 2 1 4 :=
  actual 0

set_option maxHeartbeats 1500000 in
theorem movePlane :
    BGen.InOrder (α := Fin 3) (β := Fin 2) (a := data) 1 2 0 2 :=
  actual 1

#print axioms moveLine
#print axioms movePlane
end PencilExample
