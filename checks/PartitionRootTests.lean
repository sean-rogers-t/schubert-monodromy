import ThreeGlobal.ExchangeUniInspect
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open ThreePlane.Compute ThreePlane.Compute.Code

namespace DegreeReview.Guards

def c (n : ℤ) := (RF.ops Empty).num n
def X : Uni Empty := [([()], c 1)]
def Xsq : Uni Empty := [([(),()],c 1)]
def Xm : Uni Empty := [([()],c 1),([],c (-1))]
def h : Uni Empty := [([(),(),()],c 1),([(),()],c (-1))]
def y (_ : Unit) := X
def x : Term Empty Unit := .var ()
def q0 : QF Empty Unit := .eq0 x
def q1 : QF Empty Unit := .eq0 (x-1)
def n0 : QF Empty Unit := .ne0 x
def n1 : QF Empty Unit := .ne0 (x-1)
def run (p : QF Empty Unit) := (probe y p h).2

#eval (deg h, deg (meet h Xsq), deg (meet Xsq h), zero (cancelTop h h))
#eval (run q0, run q1, run (.and q0 q1), run (.and q1 q0))
#eval (run n0, run n1, run (.or n0 n1), run (.and n0 n1))
#eval (run (.and q0 n1), run (.and q1 n0))
#eval (deg (probe y q0 h).1, deg (probe y q1 h).1)

theorem conflict : run q0 = true ∧ run q1 = true ∧ run (.and q0 q1) = false := by
  decide +kernel

theorem asymmetry :
    run n0 = false ∧ run n1 = false ∧ run (.or n0 n1) = true ∧
    run (.and q0 n1) = true ∧ run (.and q1 n0) = true := by
  decide +kernel

/- The order determines which consistent assignment is returned. -/
def pair (i : Bool) := if i then q1 else q0
def runPair (l : List Bool) :=
  let r := batch y pair l h
  (deg r.1, r.2 false, r.2 true)

#eval (runPair [false,true],runPair [true,false])
#eval (runPair [false,true,false],runPair [true,false,true])
#eval (answers y pair h false,answers y pair h true)

theorem orderAttack :
    runPair [false,true] = (1,true,false) ∧
    runPair [true,false] = (1,false,true) ∧
    runPair [false,true,false] = (1,true,false) ∧
    runPair [true,false,true] = (1,false,true) := by
  decide +kernel

/- Guard against apparent high degree from cancelling words. Also try a
   malformed fraction with identically zero denominator. It denotes 1. -/
def fake : Uni Empty := [([(),()],c 1),([(),()],c (-1)),([],c 1)]
def fakeDen : Uni Empty := Raw.con (Raw.con 1,[([],1),([],-1)])
def vanish : Uni Empty := [([()],c 1),([()],c (-1))]

theorem cancellation :
    deg fake = 0 ∧ zero fake = false ∧ nonconstant fake = false ∧
    zero vanish = true ∧ zero fakeDen = false ∧
    (restrictZero h fakeDen).2 = false ∧ (restrictZero h vanish).2 = true ∧
    deg (meet h vanish) = 3 ∧ deg (meet vanish h) = 3 ∧
    zero (meet vanish vanish) = true := by
  decide +kernel

theorem repeatedRoot :
    deg (meet h Xsq) = 2 ∧ deg (meet Xsq h) = 2 ∧
    deg (meet h X) = 1 ∧ deg (meet X h) = 1 ∧
    deg (common 0 h Xm) = 3 ∧ deg (meet h Xm) = 1 ∧
    zero (cancelTop h h) = true := by
  decide +kernel

def p : List (Term Empty Unit) := [x*x*(x-1)]
def valid : Yes p := (h,y,fun _ => Raw.con (c 1))
def fakeValid : Yes p := (fake,y,fun _ => h)

theorem inclusion : checkYes p valid = true ∧ checkYes p fakeValid = false := by
  decide +kernel

/- The global theorem says the two answers are complementary, independently
   of their enumeration order. This does not assume the modulus squarefree. -/
theorem complementary (w : Yes p) (ok : checkYes p w = true) :
    answers w.2.1 pair w.1 false = true ↔ answers w.2.1 pair w.1 true ≠ true := by
  let E := AlgebraicClosure (Base Empty)
  obtain ⟨z,hz,H⟩ := answers_realized E w.2.1 pair w.1 (Bool.and_eq_true_iff.mp ok).1
  have e := at_witness ok hz (x*x*(x-1)) List.mem_cons_self
  rw [H, ne_eq, H]
  simp only [pair, Bool.false_eq_true, ↓reduceIte, q0, q1, QF.Holds, Term.eval_mul,
    Term.eval_sub, Term.eval_one, sub_eq_zero, mul_eq_zero, or_self] at e ⊢
  constructor
  · exact fun g f => zero_ne_one (g.symm.trans f)
  exact e.resolve_right

#print axioms inclusion
#print axioms cancellation
#print axioms repeatedRoot
#print axioms orderAttack
#print axioms complementary
#print axioms conflict
#print axioms probe_ok
#print axioms meet_iff

end DegreeReview.Guards
