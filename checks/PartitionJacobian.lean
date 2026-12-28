import ThreeGlobal.ExchangeJacobianCodeClassify
open ThreePlane.Compute ThreePlane.Compute.Jacobian
#eval inspect 0 0 []
#eval inspect 0 1 [[],[]]
#eval inspect 1 0 [[0]]
#eval inspect 1 1 [[1,0]]
#eval classifyScreened 1 0 [[], [0]]
#eval passes (n:=1) (fun (_:Fin 1) (_:Fin 2)=>0) 1 (fun _=>0)
#eval passes (n:=1) (fun (_:Fin 1) (_:Fin 2)=>0) 0 (fun _=>0)
#eval full (matrix (fun i : Fin 2 => Term.par i))
#eval full (matrix (fun _ : Fin 2 => Term.par (0:Fin 2)))
#print axioms ThreePlane.Compute.Jacobian.classifyScreened_eq
#print axioms ThreePlane.Compute.Jacobian.passes_iff
#print axioms ThreePlane.Compute.Jacobian.inspect_valid
#eval inspect 1 1 [[1]]
#eval classifyScreened 1 1 [[1]]
#print axioms ThreePlane.Compute.Jacobian.rowFull_eq
#eval report 1 1 [[1]]
#eval report 1 1 [[2]]
#eval report 2 0 []
#eval report 1 0 [[0],[],[0]]
#eval inspect 2 0 []
def exampleMatrix (c : ℤ) : Matrix (Fin 2) (Fin 2) (Expr (Fin 2)) :=
  let x := Term.par (0 : Fin 2)
  let y := Term.par (1 : Fin 2)
  Matrix.of fun i j => if i = 0 then (if j = 0 then x else y)
    else if j = 0 then x * x else y * x + Term.lit c
#eval (rowFull (exampleMatrix 0), full (exampleMatrix 0))
#eval (rowFull (exampleMatrix 1), full (exampleMatrix 1))
#print axioms ThreePlane.Compute.Jacobian.report_iff
#print axioms ThreePlane.Compute.Jacobian.twice_iff
#print axioms ThreePlane.Compute.Jacobian.mem_support_iff
#print axioms ThreePlane.Compute.Jacobian.values_eq
#print axioms ThreePlane.Compute.Jacobian.diagonal_positive
#print axioms ThreePlane.Compute.Jacobian.inspect_zero
#print axioms ThreePlane.Compute.Jacobian.inspect_one
#print axioms ThreePlane.Compute.Jacobian.inspect_many
