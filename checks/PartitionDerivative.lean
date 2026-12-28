import ThreeGlobal.ExchangeDerivativeMatrix

/-! Independent consumer. Integer arithmetic on the generated formula is
enough at integer specializations, even for roots outside the rationals. -/

open ThreePlane.Compute ThreePlane.Compute.Eliminate
namespace PartitionDerivative

variable {T σ : Type} (x : T → ℤ) (y : σ → ℤ)

def check : QF T σ → Bool
  | .truth => true
  | .falsity => false
  | .eq0 a => decide (a.eval x y = 0)
  | .ne0 a => decide (a.eval x y ≠ 0)
  | .and p q => check p && check q
  | .or p q => check p || check q

variable (E : Type) [Field E] [CharZero E]

omit [CharZero E] in
theorem eval_cast (p : Term T σ) :
    p.eval (fun i => (x i : E)) (fun i => (y i : E)) = ((p.eval x y : ℤ) : E) := by
  induction p <;> simp [Term.eval, *]

theorem check_iff (p : QF T σ) :
    check x y p = true ↔ QF.Holds (fun i => (x i : E)) (fun i => (y i : E)) p := by
  induction p <;> simp [check, QF.Holds, eval_cast x y E, *]

theorem consumer [IsAlgClosed E] [DecidableEq σ] (i : σ) (f : List (Term T σ))
    (g : Term T σ) :
    check x y (derivativeTests i f g) = true ↔
      ∃ z : E, (∀ p ∈ f, Term.eval (fun t => (x t : E)) (put i z (fun j => (y j : E))) p = 0)
        ∧ Term.eval (fun t => (x t : E)) (put i z (fun j => (y j : E))) g ≠ 0 := by
  rw [check_iff x y E,derivativeTests_iff]

abbrev P := Term Unit Bool
def X : P := .var false
def a : P := .var true
def b : P := .par ()
def run (f : List P) (g : P) (u v : ℤ) :=
  check (fun _ => v) (fun i => if i then u else 719) (derivativeTests false f g)

def test (f : List P) (g : P) := run f g 0 0

/-- info: [true, false, true, false, false, true] -/
#guard_msgs in
#eval [test [] 1, test [] 0, test [] X, test [1] 1, test [X-X] 0, test [X-X] (X*(X-1))]

/-- info: [false, true, true, false, true, false] -/
#guard_msgs in
#eval [test [X*X] X, test [X*X] 1, test [X*X,X] 1, test [X*X,X] X,
  test [X*X+1] 1, test [X*X+1,X-1] 1]

/-- info: [true, true, false] -/
#guard_msgs in
#eval [test [X*X-X] X, test [X*X-X] (X-1), test [X*X-X] (X*(X-1))]

/- The linear equation contributes the only rank-increasing target.
   Its root is the last grid node. -/
def L := X - Term.lit 3
/-- info: [true, false, true] -/
#guard_msgs in
#eval [test [L*L,L] 1, test [L*L,L] L, test [L,L*L] 1]

/- Specialization drops the degree or kills the equation. -/
def drop := run [a*X*X + b*X] X
/-- info: [true, false, false, true] -/
#guard_msgs in
#eval [drop 0 0, drop 0 1, drop 1 0, drop 1 1]

/- Fixed equations stay outside the matrix. -/
/-- info: [false, true, false, true] -/
#guard_msgs in
#eval [run [a,X-b] 1 1 2, run [a,X-b] 1 0 2, run [a,b] X 0 3, run [a,b] X 0 0]

/- Cubic with both multiple and simple roots. -/
def h := X*X*(X-1)
/-- info: [true, true, false, false] -/
#guard_msgs in
#eval [test [h] X, test [h] (X-1), test [h] (X*(X-1)), test [h] 0]

/- All 27 specializations of two prescribed roots and a forbidden point. -/
def choices : List ℤ := [-1,0,1]
/-- info: true -/
#guard_msgs in
#eval choices.all fun u => choices.all fun v => choices.all fun w =>
  run [(X-a)*(X-b)] (X-Term.lit w) u v == decide (u ≠ w ∨ v ≠ w)

/- A high degree and zero active equations must avoid rank enumeration. -/
/-- info: true -/
#guard_msgs in
#eval test [] (power X 20)

theorem repeated_rejected [IsAlgClosed E] :
    QF.Holds (fun _ : Unit => (0 : E)) (fun _ : Bool => (0 : E))
      (derivativeTests false [X*X] X) ↔ False := by
  rw [derivativeTests_iff]
  simp [X,put]

theorem second_target [IsAlgClosed E] :
    QF.Holds (fun _ : Unit => (0 : E)) (fun _ : Bool => (0 : E))
      (derivativeTests false [L*L,L] 1) := by
  rw [derivativeTests_iff]
  exact ⟨3,by simp [L,X,Term.eval,put],by simp⟩

/- A uniform proof for arbitrary roots u,v and excluded point w. -/
theorem quadratic [IsAlgClosed E] (u v w : E) :
    QF.Holds (fun t : Bool => if t then w else v) (fun i : Bool => if i then u else 0)
      (derivativeTests false [((Term.var false - Term.var true) *
        (Term.var false - Term.par false))] (Term.var false - Term.par true)) ↔
        u ≠ w ∨ v ≠ w := by
  rw [derivativeTests_iff]
  simp [put,sub_eq_zero]

#print axioms quadratic
#print axioms consumer
#print axioms repeated_rejected
#print axioms second_target
#print axioms derivative_no_point_iff
#print axioms derivative_bounded
#print axioms derivative_grid
#print axioms derivative_rank_ge
#print axioms derivative_rank_iff
#print axioms derivative_cut_iff
#print axioms derivativeTestsAt_iff
#print axioms derivativeTests_iff
#print axioms derivativeTests_iff_projectTests

end PartitionDerivative
