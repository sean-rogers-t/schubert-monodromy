module

public import Schubert.PairTransport
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

/-!
# Exceptional parameters on polynomial paths

A polynomial path which is dominant over a countable coefficient field
meets dependent tuples at most countably often. In particular the line
between independent tuples can be followed by a suitable complex path.
-/

noncomputable section
namespace Schubert.Pair
open Polynomial

variable {k K σ : Type} [Field k] [Field K] [Algebra k K]

theorem eval_tuple (v : σ → K[X]) (P : MvPolynomial σ k) (t : K) :
    eval t (MvPolynomial.aeval v P) =
      MvPolynomial.aeval (fun i => eval t (v i)) P := by
  let f : K[X] →ₐ[k] K :=
    { toRingHom := evalRingHom t
      commutes' := fun a => eval_C }
  exact DFunLike.congr_fun (MvPolynomial.comp_aeval v f) P

variable [Countable k] [Countable σ]

theorem countable_bad_parameters (v : σ → K[X])
    (dom : AlgebraicIndependent k v) :
    {t : K | ¬ AlgebraicIndependent k (fun i => eval t (v i))}.Countable := by
  have : Countable (MvPolynomial σ k) := AddMonoidAlgebra.coeff_injective.countable
  let X := {P : MvPolynomial σ k // P ≠ 0}
  let bad := fun P : X => {t | IsRoot (MvPolynomial.aeval v P.val) t}
  have ct (P : X) : (bad P).Countable :=
    (finite_setOfPred_isRoot (fun h => P.property (dom.eq_zero_of_aeval_eq_zero _ h))).countable
  refine (Set.countable_iUnion ct).mono ?_
  intro t ht
  by_contra h
  apply ht
  apply algebraicIndependent_iff.mpr
  intro P hp
  by_contra hn
  apply h
  apply Set.mem_iUnion.mpr
  refine ⟨⟨P,hn⟩,?_⟩
  change eval t (MvPolynomial.aeval v P) = 0
  rw [eval_tuple,hp]

def interpolate (x y : σ → K) (t : K) (i : σ) := x i + t * (y i - x i)

omit [Countable σ] in
@[simp] theorem interpolate_zero (x y : σ → K) : interpolate x y 0 = x := by
  ext; simp [interpolate]

omit [Countable σ] in
@[simp] theorem interpolate_one (x y : σ → K) : interpolate x y 1 = y := by
  ext; simp [interpolate]

theorem countable_exceptions {x : σ → K} (hx : AlgebraicIndependent k x) (y : σ → K) :
    {t : K | ¬ AlgebraicIndependent k (interpolate x y t)}.Countable := by
  let v : σ → K[X] := fun i => C (x i) + X * C (y i - x i)
  have eq (t : K) : (fun i => eval t (v i)) = interpolate x y t := by
    funext i
    simp [v,interpolate]
  have h : AlgebraicIndependent k v := by
    apply algebraicIndependent_iff.mpr
    intro P hp
    have he := eval_tuple v P 0
    rw [hp,eval_zero,eq,interpolate_zero] at he
    exact hx.eq_zero_of_aeval_eq_zero P he.symm
  simpa only [eq] using countable_bad_parameters v h

end Schubert.Pair
