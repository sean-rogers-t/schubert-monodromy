module

public import Schubert.InertiaCover

@[expose] public section

/-! # Integral closure in a finite Galois extension

A common Galois extension of the two fraction fields provides the
finite invariant cover. It is the integral closure inside that field,
not an assumed Galois action on the original finite flat map.
-/

noncomputable section
namespace Schubert.Inertia

variable (R S F K L E Ω : Type*) [CommRing R] [CommRing S] [IsDomain R]
  [Algebra R S] [Algebra.IsIntegral R S] [IsIntegrallyClosed R] [IsIntegrallyClosed S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Field K] [Algebra S K] [IsFractionRing S K]
  [Field L] [Algebra R L] [Algebra S L] [Algebra F L] [Algebra K L]
  [IsScalarTower R S L] [IsScalarTower R F L] [IsScalarTower S K L]
  [FiniteDimensional F L] [FiniteDimensional K L] [IsGalois F L] [IsGalois K L]
  [Field E] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
  [IsAlgClosed E] [CharZero E] [Normal F E]
  [Field Ω] [Algebra R Ω] [IsAlgClosed Ω] [CharZero Ω]

include K L in
theorem swap_of_galois
    (count : Nat.card (S →ₐ[R] Ω) + 1 = Nat.card (S →ₐ[R] E)) :
    ∃ (σ : E ≃ₐ[F] E) (f g : S →ₐ[R] E), f ≠ g ∧
      (σ.restrictScalars R).toAlgHom.comp f = g ∧
      (σ.restrictScalars R).toAlgHom.comp g = f ∧
      ∀ h : S →ₐ[R] E, h ≠ f → h ≠ g → (σ.restrictScalars R).toAlgHom.comp h = h := by
  let C := integralClosure R L
  let i : S →ₐ[R] C := IsIntegralClosure.lift R C L
  let := i.toRingHom.toAlgebra
  have : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq fun r => (i.commutes r).symm
  have : IsScalarTower S C L := IsScalarTower.of_algebraMap_eq fun s =>
    (IsIntegralClosure.algebraMap_lift R C L s).symm
  have : IsFractionRing C L := IsIntegralClosure.isFractionRing_of_finite_extension R F L C
  have : IsIntegralClosure C S L := IsIntegralClosure.tower_top (R:=R)
  have : Algebra.IsIntegral R C := IsIntegralClosure.isIntegral_algebra R L
  have : Algebra.IsIntegral S C := IsIntegralClosure.isIntegral_algebra S L
  have : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).mpr (by
    intro r s hrs
    apply IsFractionRing.injective R F
    apply (algebraMap F L).injective
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R C L,IsScalarTower.algebraMap_apply R C L,hrs])
  have : FaithfulSMul S C := (faithfulSMul_iff_algebraMap_injective S C).mpr (by
    intro r s hrs
    apply IsFractionRing.injective S K
    apply (algebraMap K L).injective
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply S C L,IsScalarTower.algebraMap_apply S C L,hrs])
  have : Finite (C ≃ₐ[R] C) := Finite.of_surjective _ (galRestrict R F L C).surjective
  have : Finite (C ≃ₐ[S] C) := Finite.of_surjective _ (galRestrict S K L C).surjective
  have := Algebra.isInvariant_of_isGalois' R F L C
  have := Algebra.isInvariant_of_isGalois' S K L C
  let e : L →ₐ[F] E := IsAlgClosed.lift
  let := e.toRingHom.toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  let j := (e.restrictScalars R).comp (IsScalarTower.toAlgHom R C L)
  have hj : Function.Injective j := e.injective.comp (IsFractionRing.injective C L)
  refine swap_of_cover R S F E Ω C j hj ?_ count
  intro t
  obtain ⟨g,rfl⟩ := (galRestrict R F L C).surjective t
  refine ⟨g.liftNormal E,?_⟩
  intro c
  change g.liftNormal E (algebraMap L E (algebraMap C L c)) =
    algebraMap L E (algebraMap C L (galRestrict R F L C g c))
  rw [AlgEquiv.liftNormal_commutes,algebraMap_galRestrict_apply R]

end Schubert.Inertia
