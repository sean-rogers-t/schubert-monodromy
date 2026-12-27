module

public import ThreeGlobal.BranchLabelPaths

/-!
# Straight-line criterion for common relative algebraic values
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open MvPolynomial ThreePlane.Cover
namespace Residual

variable {K L F R I J : Type} [Field K] [Field L] [Field F] [CommRing R]
    [Algebra K L] [Algebra K R] [Algebra K F]


open Branch
open scoped Polynomial

theorem independent_base {x z : J → L} (b : I → MvPolynomial J K)
    (h : AlgebraicIndependent K (aeval x ∘ b)) (hz : AlgebraicIndependent K z) :
    AlgebraicIndependent K (aeval z ∘ b) := by
  intro p q e
  have eq : aeval b p = aeval b q := hz (by rw [comp_aeval_apply,comp_aeval_apply]; exact e)
  exact h (by simpa only [Function.comp_def,comp_aeval_apply] using congrArg (aeval x) eq)

private def path (z x : J → L) : J → L[X] :=
  fun i => Polynomial.C (z i) + Polynomial.X * (Polynomial.C (x i) - Polynomial.C (z i))

private def ev (K : Type) [Field K] [Algebra K L] (t : L) : L[X] →ₐ[K] L :=
  (Polynomial.aeval t).restrictScalars K

private theorem eval_path (z x : J → L) (t : L) :
    ev K t ∘ path z x = line z x t := by
  funext i
  change Polynomial.aeval t (path z x i) = z i + t • (x i - z i)
  simp [path]

theorem segment [Infinite L] [Finite J] (b : I → MvPolynomial J K)
    {x y z : J → L} (hx : AlgebraicIndependent K x)
    (hy : AlgebraicIndependent K y) (hz : AlgebraicIndependent K z)
    (hi : AlgebraicIndependent K (aeval x ∘ b))
    (same : ∀ t : L, aeval (line z x t) ∘ b = aeval (line z y t) ∘ b)
    (p q : MvPolynomial J K) (hq : q ≠ 0)
    (ha : IsAlgebraic (Algebra.adjoin K (Set.range (aeval x ∘ b))) (aeval x p / aeval x q))
    (hb : IsAlgebraic (Algebra.adjoin K (Set.range (aeval y ∘ b))) (aeval y p / aeval y q)) :
    aeval x p / aeval x q = aeval y p / aeval y q := by
  let T := L[X]
  let A := FractionRing T
  let E := AlgebraicClosure A
  let j := IsScalarTower.toAlgHom K T E
  have hj : Function.Injective j := by
    change Function.Injective (algebraMap T E)
    rw [IsScalarTower.algebraMap_eq T A E]
    exact (algebraMap A E).injective.comp (IsFractionRing.injective T A)
  have e (w : J → L) : ev K 1 ∘ path z w = w := by
    rw [eval_path,line,one_smul,add_sub_cancel]
  have c (w : J → L) : ev K 0 ∘ path z w = z := by
    rw [eval_path,line,zero_smul,add_zero]
  have rel : aeval (path z x) ∘ b = aeval (path z y) ∘ b := by
    funext i
    apply Polynomial.funext
    intro t
    have a := congrFun (same t) i
    rw [← eval_path (K := K),← eval_path (K := K),Function.comp_apply,Function.comp_apply,
      eval_comp,eval_comp] at a
    rw [← Polynomial.coe_aeval_eq_eval t]
    exact a
  have ans := compare b j hj (IsScalarTower.toAlgHom K L E) (ev K 0) (ev K 1)
    (path z x) (path z y) (by rwa [e]) (by rwa [e]) rel (by rw [c,c])
    (by rwa [c]) (by rw [c]; exact independent_base b hi hz) p q hq
    (by rwa [e]) (by rwa [e])
  rwa [e,e] at ans

end Residual

end ThreePlane.Exchange
