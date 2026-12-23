module

public import ThreeBridge

@[expose] public section

/-! # Specialization at a fixed place

For a finite dominant map of integral affine schemes over a normal base, a
single place on the integral closure of the base in its algebraic closure
reaches every geometric point of the prescribed fiber. Only the finite normal
closure of the source fraction field is needed for the orbit argument.
-/

noncomputable section
namespace ThreePlane.Place

variable (R S F E L : Type) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [Algebra R S] [Module.Finite R S] [FaithfulSMul R S] [IsIntegrallyClosed R]
  [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
  [Field E] [Algebra F E] [Algebra R E] [IsScalarTower R F E] [IsAlgClosure F E]
  [Field L] [CharZero L] [Algebra R L] [IsAlgClosed L]

omit [IsDomain S] [FaithfulSMul R S] [CharZero F] [IsAlgClosure F E] in
private theorem onto_galois (K N : Type) [Field K] [Algebra S K] [IsFractionRing S K]
    [Field N] [Algebra R N] [Algebra S N] [Algebra F N] [Algebra K N]
    [IsScalarTower R S N] [IsScalarTower R F N] [IsScalarTower S K N]
    [FiniteDimensional F N] [IsGalois F N] (e : N →ₐ[F] E)
    (ψ : integralClosure R E →ₐ[R] L) (x : S →ₐ[R] L) :
    ∃ f : S →ₐ[R] integralClosure R E, ψ.comp f = x := by
  let C := integralClosure R N
  let i : S →ₐ[R] C := IsIntegralClosure.lift R C N
  let := i.toRingHom.toAlgebra
  have : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq fun r => (i.commutes r).symm
  have : IsScalarTower S C N := IsScalarTower.of_algebraMap_eq fun s =>
    (IsIntegralClosure.algebraMap_lift R C N s).symm
  have : IsFractionRing C N := IsIntegralClosure.isFractionRing_of_finite_extension R F N C
  have : IsIntegralClosure C S N := IsIntegralClosure.tower_top (R := R)
  have : Algebra.IsIntegral S C := IsIntegralClosure.isIntegral_algebra S N
  have : FaithfulSMul S C := (faithfulSMul_iff_algebraMap_injective S C).mpr (by
    intro r s hrs
    apply IsFractionRing.injective S K
    apply (algebraMap K N).injective
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply S C N, IsScalarTower.algebraMap_apply S C N, hrs])
  have : Finite (C ≃ₐ[R] C) := Finite.of_surjective _ (galRestrict R F N C).surjective
  have := Algebra.isInvariant_of_isGalois' R F N C
  let j : C →ₐ[R] integralClosure R E := (e.restrictScalars R).mapIntegralClosure
  obtain ⟨σ, hσ⟩ := Schubert.Inertia.lifts (ψ.comp j) x
  exact ⟨j.comp (σ.toAlgHom.comp i), AlgHom.ext fun s => (hσ s).symm⟩

include F in
omit [IsDomain S] [FaithfulSMul R S] in
private theorem onto_aux (K : Type) [Field K] [Algebra S K] [IsFractionRing S K]
    [Algebra R K] [Algebra F K] [IsScalarTower R S K] [IsScalarTower R F K]
    [FiniteDimensional F K]
    (ψ : integralClosure R E →ₐ[R] L) (x : S →ₐ[R] L) :
    ∃ f : S →ₐ[R] integralClosure R E, ψ.comp f = x := by
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  let e : K →ₐ[F] E := IsAlgClosed.lift
  let := e.toRingHom.toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  let N := ↥(IntermediateField.normalClosure F K E)
  let : Algebra R N := ((algebraMap F N).comp (algebraMap R F)).toAlgebra
  let : Algebra S N := ((algebraMap K N).comp (algebraMap S K)).toAlgebra
  have : IsScalarTower R F N := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower S K N := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R K N := IsScalarTower.to₁₃₄ R F K N
  have : IsScalarTower R S N := IsScalarTower.to₁₂₄ R S K N
  exact onto_galois R S F E L K N (IntermediateField.normalClosure F K E).val ψ x

include F in
/-- A fixed place of the integral closure specializes onto the entire geometric fiber. -/
theorem onto (ψ : integralClosure R E →ₐ[R] L) (x : S →ₐ[R] L) :
    ∃ f : S →ₐ[R] integralClosure R E, ψ.comp f = x := by
  let K := FractionRing S
  have : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective R S)
  have inj : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R S K]
    exact (IsFractionRing.injective S K).comp (FaithfulSMul.algebraMap_injective R S)
  let : Algebra F K := (IsFractionRing.lift (K := F) inj).toAlgebra
  have : IsScalarTower R F K :=
    IsScalarTower.of_algebraMap_eq fun r => (IsFractionRing.lift_algebraMap inj r).symm
  have : FiniteDimensional F K := FiniteDimensional.of_finrank_pos (by
    rw [IsFractionRing.finrank_eq R F S K]
    exact Module.finrank_pos_iff.mpr inferInstance)
  exact onto_aux R S F E L K ψ x

end ThreePlane.Place
