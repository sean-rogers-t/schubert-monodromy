module

public import ThreeCover.Comparison
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
The product comparison only needs identification of the points and their
local rings. Artinian decomposition here retains the nilpotents.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Frame

open Affine Cover Module MvPolynomial
open scoped TensorProduct

variable {K L E₀ ι : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
  [Field E₀] [Algebra K E₀] [Fintype ι]
variable {n k m : ℕ} {a : ι → Fin k → ℕ}
  {g : ι → Frame L (Fin n)} {g₀ : ι → Frame E₀ (Fin n)}
  {H : Submodule L (Fin n → L)}

abbrev atSolution (P : ↥(solutions g a m)) :=
  Solution.fiberRing (show Solution g a m P.val from P.property)

/-- Only local identifications are required, with possibly unrelated
choices of projection at different points. -/
def compareLocally {A : Type*} [CommRing A] [Algebra L A] [IsArtinianRing A]
    (i : PrimeSpectrum A ≃ ↥(solutions g a m))
    (l : ∀ x : PrimeSpectrum A, Localization.AtPrime x.asIdeal ≃ₐ[L] atSolution (i x)) :
    A ≃ₐ[L] localFactors g a m :=
  ((PrimeSpectrum.toPiLocalizationEquiv A).restrictScalars L).trans
    ((AlgEquiv.piCongrRight l).trans (AlgEquiv.piCongrLeft L atSolution i))

variable (R S F E : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Field F] [Algebra R F] [Field E] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
  [IsDomain R] [IsDomain S] [Module.Finite R S] [FaithfulSMul R S]
  [IsIntegrallyClosed R] [IsIntegrallyClosed S] [Module.Free R S]
  [CharZero F] [IsFractionRing R F] [IsAlgClosure F E]
  [Algebra R L] [IsAlgClosed L] [CharZero L]

theorem monodromy_of_local_rings (p : Shape a n m)
    (hi : AlgebraicIndependent K (flagEntries g₀)) (h₀ : ∃ H, Solution g₀ a m H)
    (ht : (aeval (R := K) (flagEntries g)).ker.height = 1)
    (hk : k ≤ 3) (h : Solution g a m H) (c : Critical H (steps g a m))
    (i : PrimeSpectrum (L ⊗[R] S) ≃ ↥(solutions g a m))
    (l : ∀ x : PrimeSpectrum (L ⊗[R] S), Localization.AtPrime x.asIdeal ≃ₐ[L] atSolution (i x)) :
    HasSwap (genericAction R S F E) ∧
      (Twice (genericAction R S F E) → Function.Surjective (genericAction R S F E)) := by
  have := IsArtinianRing.of_finite L (L ⊗[R] S)
  exact conditional_monodromy R S F E p hi h₀ ht hk h c (Or.inl ⟨compareLocally i l⟩)

end ThreePlane.Frame
