module

public import Schubert.InertiaCard
public import Schubert.InertiaSpecialCard

@[expose] public section

/-! # A transposition on fraction field embeddings -/

noncomputable section
namespace Schubert.Inertia

variable (R S F K E Ω : Type*) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [Algebra R S] [Module.Finite R S] [FaithfulSMul R S]
  [IsIntegrallyClosed R] [IsIntegrallyClosed S]
  [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
  [Field K] [Algebra S K] [IsFractionRing S K]
  [Algebra R K] [Algebra F K] [IsScalarTower R S K] [IsScalarTower R F K]
  [Field E] [Algebra F E] [IsAlgClosure F E]
  [Field Ω] [CharZero Ω] [Algebra R Ω] [IsAlgClosed Ω]

/-- If one geometric point is lost under specialization, some
automorphism of the algebraic closure exchanges exactly two
embeddings of the generic source field. -/
theorem transposition (count : Nat.card (S →ₐ[R] Ω) + 1 = Module.finrank F K) :
    ∃ (σ : E ≃ₐ[F] E) (f g : K →ₐ[F] E), f ≠ g ∧
      σ.toAlgHom.comp f = g ∧ σ.toAlgHom.comp g = f ∧
      ∀ h : K →ₐ[F] E, h ≠ f → h ≠ g → σ.toAlgHom.comp h = h := by
  let : Algebra R E := ((algebraMap F E).comp (algebraMap R F)).toAlgebra
  have : IsScalarTower R F E := IsScalarTower.of_algebraMap_eq' rfl
  rw [IsFractionRing.finrank_eq R F S K,← card R S F E] at count
  let e := genericEquiv R S F K E
  obtain ⟨σ,u,v,ne,hu,hv,fixed⟩ := affine_transposition R S F E Ω count
  obtain ⟨f,rfl⟩ := e.surjective u
  obtain ⟨g,rfl⟩ := e.surjective v
  refine ⟨σ,f,g,fun h => ne (congrArg e h),e.injective hu,e.injective hv,?_⟩
  intro h hf hg
  exact e.injective (fixed (e h) (e.injective.ne hf) (e.injective.ne hg))

end Schubert.Inertia
