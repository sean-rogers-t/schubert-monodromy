module

public import Schubert.InertiaGalois

@[expose] public section

/-! # A transposition for generic points of a normal affine cover

Given a finite dominant map of normal integral affine schemes in
characteristic zero, a geometric special fiber with one fewer point
than the geometric generic fiber supplies a transposition. There is
no hypothesis on how many points ramify or how an inertia group acts.
-/

noncomputable section
namespace Schubert.Inertia

variable (R S F E Ω : Type*) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [Algebra R S] [Module.Finite R S] [FaithfulSMul R S]
  [IsIntegrallyClosed R] [IsIntegrallyClosed S]
  [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
  [Field E] [Algebra F E] [Algebra R E] [IsScalarTower R F E] [IsAlgClosure F E]
  [Field Ω] [CharZero Ω] [Algebra R Ω] [IsAlgClosed Ω]

omit [IsDomain S] [FaithfulSMul R S] in
theorem swap_aux (K : Type*) [Field K] [Algebra S K] [IsFractionRing S K]
    [Algebra R K] [Algebra F K] [IsScalarTower R S K] [IsScalarTower R F K]
    [FiniteDimensional F K]
    (count : Nat.card (S →ₐ[R] Ω) + 1 = Nat.card (S →ₐ[R] E)) :
    ∃ (σ : E ≃ₐ[F] E) (f g : S →ₐ[R] E), f ≠ g ∧
      (σ.restrictScalars R).toAlgHom.comp f = g ∧
      (σ.restrictScalars R).toAlgHom.comp g = f ∧
      ∀ h : S →ₐ[R] E, h ≠ f → h ≠ g → (σ.restrictScalars R).toAlgHom.comp h = h := by
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  let e : K →ₐ[F] E := IsAlgClosed.lift
  let := e.toRingHom.toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  let L := ↥(IntermediateField.normalClosure F K E)
  let : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
  let : Algebra S L := ((algebraMap K L).comp (algebraMap S K)).toAlgebra
  have : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower S K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R K L := IsScalarTower.to₁₃₄ R F K L
  have : IsScalarTower R S L := IsScalarTower.to₁₂₄ R S K L
  have : FiniteDimensional K L := Module.Finite.right F K L
  have : IsGalois K L := IsGalois.tower_top_of_isGalois F K L
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  exact swap_of_galois R S F K L E Ω count

theorem affine_transposition
    (count : Nat.card (S →ₐ[R] Ω) + 1 = Nat.card (S →ₐ[R] E)) :
    ∃ (σ : E ≃ₐ[F] E) (f g : S →ₐ[R] E), f ≠ g ∧
      (σ.restrictScalars R).toAlgHom.comp f = g ∧
      (σ.restrictScalars R).toAlgHom.comp g = f ∧
      ∀ h : S →ₐ[R] E, h ≠ f → h ≠ g → (σ.restrictScalars R).toAlgHom.comp h = h := by
  let K := FractionRing S
  have tors : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective R S)
  have inj : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R S K]
    exact (IsFractionRing.injective S K).comp (FaithfulSMul.algebraMap_injective R S)
  let : Algebra F K := (IsFractionRing.lift (K:=F) inj).toAlgebra
  have : IsScalarTower R F K :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap inj r).symm
  have : FiniteDimensional F K := FiniteDimensional.of_finrank_pos (by
    rw [IsFractionRing.finrank_eq R F S K]
    exact Module.finrank_pos_iff.mpr inferInstance)
  exact swap_aux R S F E Ω K count

end Schubert.Inertia
