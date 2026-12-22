module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Extending a derivation to a larger field

In characteristic zero any transcendence basis gives a separable algebraic
extension of the purely transcendental field. Formal smoothness then makes
the map on differentials injective after base change. Split it over the
larger field and use the universal property of Kähler differentials.
-/

namespace Schubert.Derivative
open TensorProduct KaehlerDifferential

/-- The extension may have arbitrary transcendence degree. -/
theorem extend {k K E : Type*} [Field k] [Field K] [Field E]
    [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E] [CharZero K]
    (D : Derivation k K K) :
    ∃ D' : Derivation k E E, ∀ x : K, D' (algebraMap K E x) = algebraMap K E (D x) := by
  have : CharZero E := Algebra.charZero_of_charZero K E
  have : Algebra.FormallySmooth K E := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K E
    have := hs.isAlgebraic_field
    exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  have hinj : Function.Injective (mapBaseChange k K E) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k K E y).mp hy
    rw [Subsingleton.elim w 0, map_zero]
  obtain ⟨r, hr⟩ := (mapBaseChange k K E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let f := (Algebra.linearMap K E).comp D.liftKaehlerDifferential
  refine ⟨((f.liftBaseChange E).comp r).compDer (KaehlerDifferential.D k E), ?_⟩
  intro x
  have h := DFunLike.congr_fun hr (1 ⊗ₜ[K] KaehlerDifferential.D k K x)
  rw [LinearMap.comp_apply, mapBaseChange_tmul, one_smul, map_D, LinearMap.id_apply] at h
  change f.liftBaseChange E (r (KaehlerDifferential.D k E (algebraMap K E x))) = _
  rw [h, LinearMap.liftBaseChange_tmul, one_smul]
  simp [f]

end Schubert.Derivative
