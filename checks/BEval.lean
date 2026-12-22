import Schubert.BEval

open Schubert BEval

#print axioms BEval.trails_eq
#print axioms BEval.number_eq
#print axioms BEval.h_eq
#print axioms BEval.q_eq
#print axioms BEval.genus_eq
#print axioms BEval.half_eq
#print axioms BEval.evaluate_eq

-- Outputs are (degree, genus, branch count).
#eval evaluate 3 2 ![2,1,1,1,1] 0
#eval evaluate 3 2 ![2,1,1,1,1] 1
#eval evaluate 3 2 ![1,1,1,1,1,1] 0
#eval evaluate 2 2 ![2,2] 0
#eval number 3 3 ![1,1,1,1,1,1,1,1,1]

-- Zero parts and a wrong total are both allowed.
#eval number 3 2 ![2,0,1,1,1,1]
#eval number 3 2 ![2,1]

example {n k m : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    (evaluate k m a i).2.2 = 2 * BGen.half k m a i := by
  rw [evaluate_eq]

