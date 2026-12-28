module

public import ThreeGlobal.ExchangeJacobianCodeRank
public import ThreeGlobal.ExchangeAlgorithmProjection
import ThreeGlobal.ExchangeSolve

/-!
# A Jacobian test on an open subset of affine space

The map and the nonvanishing conditions are integer expressions.
Surjectivity on an arbitrary independent tuple can be checked in the
rational function field. The proof uses transfer of existential formulas
between algebraically closed extensions. The test itself evaluates only
the symbolic Jacobian.
-/

@[expose] public section
namespace ThreePlane.Exchange.Algorithm.Joint

open ThreePlane.Compute ThreePlane.Compute.Jacobian MvPolynomial

variable {T α γ K L : Type} [Field K] [Field L]

private def asVar : Expr T → Term α T
  | .lit k => .lit k
  | .par i => .var i
  | .var i => i.elim
  | .plus a b => .plus (asVar a) (asVar b)
  | .times a b => .times (asVar a) (asVar b)

private theorem eval_asVar (x : α → L) (y : T → L) (a : Expr T) :
    (asVar a).eval x y = a.eval y Empty.elim := by
  induction a with
  | lit | par => rfl
  | var i => exact i.elim
  | plus _ _ ha hb => rw [asVar,Term.eval,Term.eval,ha,hb]
  | times _ _ ha hb => rw [asVar,Term.eval,Term.eval,ha,hb]

private theorem eval_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (z : T → A) (a : Expr T) :
    f (a.eval z Empty.elim) = a.eval (f ∘ z) Empty.elim := by
  induction a with
  | lit n => exact map_intCast f n
  | par => rfl
  | var i => exact i.elim
  | plus _ _ ha hb => rw [Term.eval,Term.eval,map_add,ha,hb]
  | times _ _ ha hb => rw [Term.eval,Term.eval,map_mul,ha,hb]

variable [Fintype α] [Encodable α] [DecidableEq α] [Fintype γ] [Encodable γ]
    [Fintype T] [Encodable T] [DecidableEq T]

private def formula (p : α → Expr T) (g : γ → Expr T) : QF α T :=
  .and (.all (Projection.enum α) fun i => .eq0 (asVar (p i) - .par i))
       (.all (Projection.enum γ) fun j => .ne0 (asVar (g j)))

private theorem transfer [IsAlgClosed L] (p : α → Expr T) (g : γ → Expr T)
    {x : α → L} (hx : AlgebraicIndependent ℤ x) :
    (formula p g).solve = true ↔
      ∃ y : T → L, (∀ i, (p i).eval y Empty.elim = x i) ∧
        ∀ j, (g j).eval y Empty.elim ≠ 0 := by
  rw [QF.solve_iff _ _ hx]
  simp only [formula,QF.Holds,QF.holds_all,Projection.mem_enum,true_implies,Term.eval_sub,
    Term.eval_par,eval_asVar,sub_eq_zero]

variable [CharZero K] [Algebra K L] [IsAlgClosed L]

omit [Fintype α] [Encodable α] [DecidableEq α] [IsAlgClosed L] in
private theorem independentInt {x : α → L} (hx : AlgebraicIndependent K x) :
    AlgebraicIndependent ℤ x :=
  hx.restrictScalars (show Function.Injective (algebraMap ℤ K) from Int.cast_injective)

/-- In characteristic zero, a polynomial tuple takes an independent value
on every nonempty principal open exactly when its Jacobian has full row rank.
A finite list of inequations permits multiple simultaneous open conditions. -/
theorem onto_iff (p : α → Expr T) (g : γ → Expr T)
    (hg : ∀ j, (g j).eval (X : T → MvPolynomial T K) Empty.elim ≠ 0)
    {x : α → L} (hx : AlgebraicIndependent K x) :
    rowFull (matrix p) = true ↔
      ∃ y : T → L, (∀ i, (p i).eval y Empty.elim = x i) ∧
        ∀ j, (g j).eval y Empty.elim ≠ 0 := by
  rw [rowFull_eq,full_matrix_iff K]
  constructor
  · intro h
    let R := MvPolynomial T K
    let F := FractionRing R
    let E := AlgebraicClosure F
    let w := IsScalarTower.toAlgHom K R F
    let j := IsScalarTower.toAlgHom K F E
    let u := j.comp w
    have hi : Function.Injective u :=
      j.injective.comp (show Function.Injective w from IsFractionRing.injective R F)
    let v : α → E := fun i => (p i).eval (u.toRingHom ∘ X) Empty.elim
    have hv : AlgebraicIndependent K v := by
      have he : v = u ∘ (fun i => (p i).eval (X : T → R) Empty.elim) :=
        funext fun i => (eval_map u.toRingHom X (p i)).symm
      rw [he]
      exact h.map hi.injOn
    apply (transfer p g (independentInt hx)).mp
    apply (transfer p g (independentInt hv)).mpr
    refine ⟨u.toRingHom ∘ X,fun _ => rfl,fun i => ?_⟩
    rw [← eval_map]
    exact (map_ne_zero_iff _ hi).mpr (hg i)
  · rintro ⟨y,hy,_⟩
    apply AlgebraicIndependent.of_comp (aeval y)
    have h : aeval (R := K) y ∘
        (fun i => (p i).eval (X : T → MvPolynomial T K) Empty.elim) = x := by
      funext i
      let f := (aeval (R := K) y).toRingHom
      have he : f ∘ X = y := funext (aeval_X y)
      exact (eval_map f X (p i)).trans (by rw [he,hy])
    rw [h]
    exact hx

end ThreePlane.Exchange.Algorithm.Joint
