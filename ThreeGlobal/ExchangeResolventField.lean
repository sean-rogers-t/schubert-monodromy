module

public import ThreeGlobal.ExchangeResolvent
public import Mathlib.Logic.Equiv.Set

/-!
# Interpreting the computed equation over the original parameter field
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.Resolvent

open Code Separate Polynomial

variable {T σ F E : Type} [DecidableEq T] [Fintype σ] [Encodable σ] [DecidableEq σ]
variable [Field F] [Field E] [Algebra F E]

def coeffs (x : T → F) (hi : AlgebraicIndependent ℤ x) : Base T →+* F :=
  IsFractionRing.lift (g := (MvPolynomial.aeval (R := ℤ) x).toRingHom) hi

omit [DecidableEq T] in
theorem coeffs_apply (x : T → F) (hi : AlgebraicIndependent ℤ x) (i : T) :
    coeffs x hi (params i) = x i :=
  (IsFractionRing.lift_algebraMap (K := Base T)
    (g := (MvPolynomial.aeval (R := ℤ) x).toRingHom) hi _).trans (MvPolynomial.aeval_X x i)

def interpret (x : T → F) (hi : AlgebraicIndependent ℤ x) (q : Uni T) : F[X] :=
  (readU q).map (coeffs x hi)

theorem interpret_deg (x : T → F) (hi : AlgebraicIndependent ℤ x) (q : Uni T) :
    (interpret x hi q).natDegree = deg q := by
  rw [interpret,natDegree_map,deg_eq]

def values (E : Type) [Field E] [Algebra F E] (P : F[X]) : Set E :=
  {z : E | aeval z P = 0}

variable [CharZero E] [IsAlgClosed E]

theorem representation (x : T → F) (hi : AlgebraicIndependent ℤ x)
    (p : QF T σ) (fin : {y | QF.Holds (algebraMap F E ∘ x) y p}.Finite) :
    let S := {y | QF.Holds (algebraMap F E ∘ x) y p}
    let q := interpret x hi (polynomial p)
    q ≠ 0 ∧ q.natDegree = S.ncard ∧ slope p ∈ trials σ S.ncard ∧
    Set.BijOn (fun y => Term.eval (algebraMap F E ∘ x) y (linear (slope p))) S
      (values E q) := by
  let j := (algebraMap F E).comp (coeffs x hi)
  let : Algebra (Base T) E := j.toAlgebra
  let X := algebraMap F E ∘ x
  have indep : AlgebraicIndependent ℤ X := by
    let f := (algebraMap F E).toIntAlgHom
    exact hi.map (f := f) f.injective.injOn
  have h : algebraMap (Base T) E ∘ params = X := by
    funext i
    exact congrArg (algebraMap F E) (coeffs_apply x hi i)
  have opt := optimal X indep h p fin
  have bij := bijects X indep h p fin
  refine ⟨(Polynomial.map_ne_zero_iff (coeffs x hi).injective).mpr bij.1,
    (interpret_deg x hi _).trans opt.2,opt.1,?_⟩
  have same : values E (interpret x hi (polynomial p)) = RootsAt E (polynomial p) := by
    ext z
    change aeval z ((readU (polynomial p)).map (coeffs x hi)) = 0 ↔
      aeval z (readU (polynomial p)) = 0
    simp only [aeval_def,eval₂_eq_eval_map,Polynomial.map_map]
    rfl
  rw [same]
  exact bij.2

end ThreePlane.Compute.Resolvent
