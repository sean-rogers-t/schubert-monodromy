module

public import ThreeGlobal.ExchangeJacobianCodeElim
public import ThreeGlobal.ProfileJacobianMinor
import ThreeGlobal.ProfileSpecialization

/-!
# A finite test of algebraic independence for integer expressions

The minor test stops at the first nonzero determinant. Fraction-free
elimination has the same return value and avoids enumerating the minors.
The fraction field occurs only in the correctness argument.
-/

@[expose] public section
namespace ThreePlane.Compute.Jacobian

open MvPolynomial ThreePlane.Profile

variable {T α : Type} [Fintype α] [Encodable α] [Fintype T] [Encodable T]
  [DecidableEq T]

/-- A nonzero maximal minor involving every row. -/
def full (A : Matrix α T (Expr T)) : Bool :=
  let r := Fintype.card α
  (QF.selections α r).any fun s =>
    (QF.selections T r).any fun t =>
      (QF.ne0 (Term.det (A.submatrix s t))).check Empty.elim

theorem full_iff {L : Type} [Field L] (x : T → L) (h : AlgebraicIndependent ℤ x)
    (A : Matrix α T (Expr T)) :
    full A = true ↔ (A.map (Term.eval x (point x Empty.elim))).rank = Fintype.card α := by
  have le := (A.map (Term.eval x (point x Empty.elim))).rank_le_card_height
  refine Iff.trans ?_ (show _ ↔ _ from ⟨fun h => le_antisymm le h, fun h => h.ge⟩)
  rw [← QF.holds_rankGE]
  simp only [full, List.any_eq_true, QF.check_iff x h, QF.rankGE, QF.holds_any]

/-- The symbolic Jacobian, with a column for each parameter. -/
def matrix (p : α → Expr T) : Matrix α T (Expr T) :=
  Matrix.of fun i j => diff j (p i)

omit [Fintype T] [Encodable T] [DecidableEq T] in
private theorem eval_frac {K : Type} [Field K] (p : Expr T)
    (y : Empty → FractionRing (MvPolynomial T K)) :
    p.eval ((algebraMap (MvPolynomial T K) (FractionRing (MvPolynomial T K))) ∘ X) y =
      algebraMap (MvPolynomial T K) (FractionRing (MvPolynomial T K)) (p.eval X Empty.elim) := by
  induction p with
  | lit n => rw [Term.eval, Term.eval, map_intCast]
  | par i => rfl
  | var i => exact i.elim
  | plus _ _ ha hb => rw [Term.eval, Term.eval, ha, hb, map_add]
  | times _ _ ha hb => rw [Term.eval, Term.eval, ha, hb, map_mul]

omit [Fintype T] [Encodable T] [Fintype α] [Encodable α] in
private theorem map_matrix (K : Type) [Field K] (p : α → Expr T)
    (y : Empty → FractionRing (MvPolynomial T K)) :
    (matrix p).map (Term.eval ((algebraMap (MvPolynomial T K)
        (FractionRing (MvPolynomial T K))) ∘ X) y) =
      Matrix.of fun i j => algebraMap (MvPolynomial T K) (FractionRing (MvPolynomial T K))
        (pderiv j ((p i).eval X Empty.elim)) := by
  ext i j
  rw [Matrix.map_apply, matrix, Matrix.of_apply, eval_frac, eval_diff, Matrix.of_apply]

omit [Fintype T] [Encodable T] [DecidableEq T] in
private theorem toInt {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    {x : T → L} (h : AlgebraicIndependent K x) : AlgebraicIndependent ℤ x :=
  h.restrictScalars (show Function.Injective (algebraMap ℤ K) from Int.cast_injective)

private theorem rowFull_eq_of_field (K : Type) [Field K] [CharZero K]
    (A : Matrix α T (Expr T)) : rowFull A = full A := by
  have h := toInt (free_variables K T)
  exact Bool.eq_iff_iff.mpr ((rowFull_iff _ h A).trans (full_iff _ h A).symm)

theorem rowFull_eq (A : Matrix α T (Expr T)) : rowFull A = full A :=
  rowFull_eq_of_field ℚ A

theorem full_matrix_iff (K : Type) [Field K] [CharZero K] (p : α → Expr T) :
    full (matrix p) = true ↔
      AlgebraicIndependent K (fun i => (p i).eval (X : T → MvPolynomial T K) Empty.elim) := by
  refine (full_iff _ (toInt (free_variables K T)) _).trans ?_
  rw [map_matrix, algebraicIndependent_iff_jacobianRank, jacobianRank]

end ThreePlane.Compute.Jacobian
