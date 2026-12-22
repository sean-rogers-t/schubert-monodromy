module

public import Schubert.CommonTangent
public import Schubert.OrderTwo
public import Schubert.Adjugate
public import Schubert.UniversalFrame
public import Schubert.TargetEquation

@[expose] public section

/-!
# The pullback in polynomial coordinates

For the upper order bound we solve the scaled differential system over
the entire polynomial ring. For the lower bound we specialize the
derivatives and realize them by derivations of the divisor field.
-/

noncomputable section
namespace Schubert.FrameMap
open Module MvPolynomial Derivative Augmented

variable {k K α β ι : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype α] [Fintype β] {a : ι → ℕ}

/-- Coordinate polynomials of the forgetful map. -/
def polynomials (k α β : Type*) [Field k] [Fintype α] [Fintype β] {ι : Type*} (a : ι → ℕ) :
    TgtIdx α β a → MvPolynomial (SrcIdx α β a) k :=
  tEquiv (a := a) (forget ((sEquiv (a := a)).symm X))

def values (z : SFrame K α β a) : TgtIdx α β a → K := tEquiv (a := a) (forget z)

theorem eval_polynomials (z : SFrame K α β a) :
    (fun j => aeval (entries z) (polynomials k α β a j)) = values z := by
  let A : MvPolynomial (SrcIdx α β a) k →ₐ[k] K := aeval (entries z)
  have h := map_polynomial (a := a) A.toRingHom X
  have var : (fun i => A.toRingHom (X i)) = sEquiv (a := a) z := funext fun i => aeval_X _ _
  rw [var, LinearEquiv.symm_apply_apply] at h
  exact h

theorem eval_pullback (z : SFrame K α β a) (b : MvPolynomial (TgtIdx α β a) k) :
    aeval (entries z) (aeval (polynomials k α β a) b) = aeval (values z) b := by
  rw [comp_aeval_apply, eval_polynomials]

variable [Fintype ι]

theorem sizes_eq (e : (ι × β) ≃ Out α β ι a) :
    Fintype.card (TgtIdx α β a) = Fintype.card (SrcIdx α β a) := by
  have hd := (sourceChange (R := ℚ) e
    (0 : SFrame ℚ α β a)).finrank_eq.trans (targetChange (0 : SFrame ℚ α β a)).finrank_eq.symm
  have h := ((sEquiv (R := ℚ) (α := α) (β := β) (a := a)).finrank_eq.symm.trans hd).trans
    (tEquiv (R := ℚ) (α := α) (β := β) (a := a)).finrank_eq
  rw [finrank_pi,finrank_pi] at h
  exact h.symm

theorem scaled_polynomial [DecidableEq β] [DecidableEq ι]
    (e : (ι × β) ≃ Out α β ι a) (j : TgtIdx α β a) :
    ∃ D : Derivation k (MvPolynomial (SrcIdx α β a) k) (MvPolynomial (SrcIdx α β a) k),
      ∀ l, D (polynomials k α β a l) =
        jacobian k (Extra α β a) e * aeval (polynomials k α β a)
          (pderiv j (X l : MvPolynomial (TgtIdx α β a) k)) := by
  let R := MvPolynomial (SrcIdx α β a) k
  let z := (sEquiv (R := R) (a := a)).symm (X : SrcIdx α β a → R)
  let u : TgtIdx α β a → R := fun l => aeval (polynomials k α β a)
    (pderiv j (X l : MvPolynomial (TgtIdx α β a) k))
  obtain ⟨v,hv⟩ := scaled_preimage e z ((tEquiv (a := a)).symm u)
  let D := mkDerivation k (sEquiv (a := a) v)
  have var : (fun i => D (X i)) = sEquiv (a := a) v := funext fun i => mkDerivation_X k _ i
  have h := derivative_polynomial (a := a) D X
  rw [var, LinearEquiv.symm_apply_apply] at h
  have he : (raw e z.2.1 z.2.2.2).det = jacobian k (Extra α β a) e :=
    congrArg Matrix.det (raw_universal k (Extra α β a) e)
  change (fun l => D (polynomials k α β a l)) = tEquiv (a := a) (differential z v) at h
  rw [hv, he, map_smul, LinearEquiv.apply_symm_apply] at h
  exact ⟨D, congrFun h⟩

theorem velocity_polynomial [CharZero K] (e : (ι × β) ≃ Out α β ι a)
    (z : SFrame K α β a) (prime : GenericDivisor k (entries z))
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin k (targetEntries (forget z))) K)
    (ram : ¬ Function.Surjective (differential z)) (i : SrcIdx α β a) :
    ∃ D : Derivation k K K, ∀ j,
      aeval (entries z) (pderiv i (polynomials k α β a j)) =
      D (aeval (entries z) (polynomials k α β a j)) := by
  let R := MvPolynomial (SrcIdx α β a) k
  let A : R →ₐ[k] K := aeval (entries z)
  let u : SrcIdx α β a → R := fun l => pderiv i (X l)
  let v := (sEquiv (a := a)).symm fun l => A (u l)
  obtain ⟨D,hD⟩ := image_velocity e z prime alg ram v
  have h := map_polynomial_diff (a := a) A.toRingHom X u
  have var : (fun i => A.toRingHom (X i)) = sEquiv (a := a) z := funext fun i => aeval_X _ _
  rw [var, LinearEquiv.symm_apply_apply] at h
  change _ = tEquiv (a := a) (differential z v) at h
  rw [hD] at h
  have der := derivative_polynomial (a := a) (pderiv (R := k) i) X
  refine ⟨D,fun j => ?_⟩
  have he := congrFun (eval_polynomials (k := k) z) j
  change aeval (entries z) (polynomials k α β a j) = _ at he
  rw [he]
  refine (congrArg A (congrFun der j)).trans ((congrFun h j).trans ?_)
  rcases j with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> rfl

end Schubert.FrameMap
