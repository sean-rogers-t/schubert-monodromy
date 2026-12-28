module

public import ThreeGlobal.ExchangeEliminateBox
public import ThreeGlobal.ExchangeSieveCover

/-! Record a scalar observable in an extra coordinate and project away
every original coordinate. A single formula works at every scalar. -/

@[expose] public section
namespace ThreePlane.Compute.Scalar

open Code Eliminate QF QF.DNF Polynomial
variable {T σ E : Type} [Field E]

def extend : QF T σ → QF T (Option σ)
  | .truth => .truth
  | .falsity => .falsity
  | .eq0 p => .eq0 (liftVar p)
  | .ne0 p => .ne0 (liftVar p)
  | .or p q => .or (extend p) (extend q)
  | .and p q => .and (extend p) (extend q)

def graph (l : Term T σ) (p : QF T σ) : QF T (Option σ) :=
  .and (.eq0 (.var none - liftVar l)) (extend p)

theorem graph_iff (x : T → E) (y : Option σ → E) (l : Term T σ) (p : QF T σ) :
    Holds x y (graph l p) ↔ y none = l.eval x (y ∘ some) ∧ Holds x (y ∘ some) p := by
  have e (a : Term T σ) : Term.eval x y (liftVar a) = Term.eval x (y ∘ some) a := by
    induction a <;> simp [liftVar,Term.eval, *]
  simp only [graph,Holds,Term.eval_sub,Term.eval_var,e,sub_eq_zero]
  apply and_congr_right
  intro _
  induction p <;> simp only [extend,Holds, *]

variable [DecidableEq T] [DecidableEq σ]

def line (i : Option σ) : Uni T :=
  if i = none then Raw.var (RF.ops T) () else (Raw.ops (RF.ops T) Unit).num 0

variable [Algebra (Base T) E]

theorem point_line (z : E) :
    Code.point (line (T := T)) z = put (none : Option σ) z (fun _ => 0) := by
  have x : readU (Raw.var (RF.ops T) ()) = X := by
    rw [readU, readM, Raw.read_var RF.model, MvPolynomial.uniqueAlgEquiv_apply,
      MvPolynomial.eval₂_X]
  funext i
  cases i <;> simp [Code.point,line,put,x,modelU.num]

variable [Fintype σ] [Encodable σ] [IsAlgClosed E] [CharZero E]

def eliminate (l : Term T σ) (p : QF T σ) : QF T (Option σ) :=
  Eliminate.reduce (rest none) (graph l p)

theorem image (l : Term T σ) (p : QF T σ) :
    locus E line (eliminate l p) =
      (fun y => l.eval (algebraMap (Base T) E ∘ params) y) ''
        {w | Holds (algebraMap (Base T) E ∘ params) w p} := by
  ext z
  rw [locus,Set.mem_ofPred_eq,point_line,eliminate,Eliminate.image_iff]
  constructor
  · rintro ⟨y,h,rfl⟩
    have e := (graph_iff _ y l p).mp h
    exact ⟨y ∘ some,e.2,e.1.symm⟩
  rintro ⟨y,h,rfl⟩
  refine ⟨fun i => i.elim (l.eval (algebraMap (Base T) E ∘ params) y) y,?_,rfl⟩
  exact (graph_iff _ _ _ _).mpr ⟨rfl,h⟩

end ThreePlane.Compute.Scalar
