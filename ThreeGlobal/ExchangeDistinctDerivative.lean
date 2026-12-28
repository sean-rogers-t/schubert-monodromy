module

public import ThreeGlobal.ExchangeUniDegree
public import Mathlib.Algebra.Polynomial.Derivative

/-! Differentiate each raw monomial before collecting like terms. -/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial
variable {T : Type} [DecidableEq T]

def diffU : Uni T → Uni T
  | [] => []
  | ([],_)::p => diffU p
  | (_::s,a)::p =>
    (s,(RF.ops T).mul a ((RF.ops T).num (s.length+1 : ℕ))) :: diffU p

private theorem read_cons (s : List Unit) (a : RF T) (p : Uni T) :
    readU ((s,a)::p) = monomial s.length (RF.read a) + readU p := by
  rw [readU,readM,Raw.read,map_add,MvPolynomial.uniqueAlgEquiv_monomial,
    unit_expo,Finsupp.single_eq_same]
  rfl

theorem read_diffU (p : Uni T) : readU (diffU p) = derivative (readU p) := by
  induction p with
  | nil => simp [diffU,readU,readM,Raw.read]
  | cons t p ih =>
    rcases t with ⟨_|⟨u,s⟩,a⟩
    · simp [diffU,ih,read_cons]
    simp only [diffU,read_cons,ih,map_add,List.length_cons,RF.model.mul,RF.model.num,
      Int.cast_natCast,derivative_monomial,Nat.add_sub_cancel]

end ThreePlane.Compute.Code