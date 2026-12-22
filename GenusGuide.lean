import Gap

/-! Read the public statements as a downstream consumer.
Run "lake env lean GenusGuide.lean" in the project directory.
Numerical example indices start at zero. -/

open Schubert

-- Generality, degree, genus and branch values
#check Special.one_input_genus
#print BGen.InOrder
#print BGen.Result
#print OneInput.PencilTheorem
#print OneInput.branchValues
#print BGen.AnalyticPencil
#print BHol.HasGenus
#print BForm.Frames
#print BForm.Hol
#print BForm.Compatible
#check BForm.compatible
#check BForm.Compatible.realize
#print BHol.HasGrowth
#print BHol.Cover.Hilbert
#print BForm.HasCanonical
#print BGen.HasEuler

-- Two proofs of Hurwitz and the determinant computation
#check BGen.pencil_hurwitz
#check BHol.Cover.trace_hurwitz
#check BHol.analytic_hurwitz
#check BGen.branch_count
#check BForm.canonical_formula
#print BCut.reduced
#print BGen.h
#print BGen.q
#print BGen.g
#print BGen.half
#check BGen.g_dual
#check BGen.g_nonneg

-- Combinatorial consequences
#print KP.rowWeight
#print KP.weightedPaths
#check Special.one_input_paths
#print KP.shifted
#check Special.one_input_order
#check Special.one_input_gap
#check KP.Gap.bound
#check KP.Gap.corner_induction
#print KP.highGenus
#check Special.one_input_minimum
#check Special.one_input_divisors

-- Executable formula and its certification
#check Special.one_input_evaluate
#check BEval.evaluate_eq
#eval BEval.evaluate 3 2 ![2,1,1,1,1] 0
#eval BEval.evaluate 3 2 ![2,1,1,1,1] 1
#eval BEval.evaluate 2 5 ![3,3,2,1,1] 0
#eval BEval.evaluate 2 5 ![3,3,2,1,1] 2
#eval BEval.evaluate 2 3 ![1,1,1,1,1,1] 5
#eval BEval.evaluate 3 4 ![3,3,2,2,1,1] 0
