module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

/-!
# Finitely many embeddings imply algebraicity in characteristic zero

Translating all the elements of a nonempty transcendence basis by the
same natural number gives infinitely many embeddings of the generated
rational function field. Each extends to the original field because
the remaining extension is algebraic and the target is algebraically closed.
-/

namespace Schubert.Derivative
open MvPolynomial

variable {F K ι : Type*} [Field F] [Field K] [Algebra F K] [CharZero K]

private theorem empty_of_finite {x : ι → K} (hx : AlgebraicIndependent F x)
    (h : Finite (↥(IntermediateField.adjoin F (Set.range x)) →ₐ[F] AlgebraicClosure K)) :
    IsEmpty ι := by
  constructor
  intro i
  let shift (n : ℕ) : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
    aeval fun j => X j + (n : MvPolynomial ι F)
  have inj (n : ℕ) : Function.Injective (shift n) := by
    let back : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
      aeval fun j => X j - (n : MvPolynomial ι F)
    have eq : back.comp (shift n) = AlgHom.id F _ := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [shift, back]
    exact Function.LeftInverse.injective (f := shift n) (g := back)
      (fun p => DFunLike.congr_fun eq p)
  let evalK : MvPolynomial ι F →ₐ[F] K := aeval x
  have hinj (n : ℕ) : Function.Injective (evalK.comp (shift n)) :=
    (algebraicIndependent_iff_injective_aeval.mp hx).comp (inj n)
  let emb (n : ℕ) : ↥(IntermediateField.adjoin F (Set.range x)) →ₐ[F] AlgebraicClosure K :=
    (IsScalarTower.toAlgHom F K (AlgebraicClosure K)).comp
      ((IsFractionRing.liftAlgHom (hinj n)).comp hx.aevalEquivField.symm.toAlgHom)
  let y := hx.aevalEquivField (algebraMap (MvPolynomial ι F) _ (X i))
  have at_y (n : ℕ) : emb n y = algebraMap K (AlgebraicClosure K) (x i + n) := by
    simp [emb, y, shift, evalK]
  have mono : Function.Injective emb := by
    intro n m eq
    have test := DFunLike.congr_fun eq y
    rw [at_y, at_y] at test
    exact Nat.cast_injective (R := K) (add_left_cancel ((algebraMap K _).injective test))
  let _ := Finite.of_injective emb mono
  exact not_finite ℕ

/-- A field with only finitely many embeddings into its algebraic closure
over the ground field has no transcendental elements. -/
theorem algebraic_of_finite_embeddings
    (h : Finite (K →ₐ[F] AlgebraicClosure K)) : Algebra.IsAlgebraic F K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  apply hs.isEmpty_iff_isAlgebraic.mp
  apply empty_of_finite hs.1
  have := hs.isAlgebraic_field
  exact Finite.of_surjective _ (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := F) (E := K) (M := AlgebraicClosure K)
    (L := ↥(IntermediateField.adjoin F (Set.range ((↑) : s → K)))))

end Schubert.Derivative
