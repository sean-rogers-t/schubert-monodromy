module

public import Schubert.InertiaSpecialize
public import Mathlib.FieldTheory.Normal.Closure

@[expose] public section

/-! # A single collision on a finite invariant cover -/

noncomputable section
namespace Schubert.Inertia

variable (R S F E Ω : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Field F] [Algebra R F] [Field E] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
  [IsAlgClosed E] [CharZero E] [Field Ω] [Algebra R Ω] [IsAlgClosed Ω] [CharZero Ω]

theorem swap_of_cover (C : Type*) [CommRing C] [IsDomain C]
    [Algebra R C] [Algebra S C] [IsScalarTower R S C] [FaithfulSMul R C]
    [FaithfulSMul S C] [Algebra.IsIntegral R C] [Algebra.IsIntegral S C]
    [Finite (C ≃ₐ[R] C)] [Algebra.IsInvariant R C (C ≃ₐ[R] C)]
    [Finite (C ≃ₐ[S] C)] [Algebra.IsInvariant S C (C ≃ₐ[S] C)]
    (j : C →ₐ[R] E) (hj : Function.Injective j)
    (extendAut : ∀ t : C ≃ₐ[R] C, ∃ σ : E ≃ₐ[F] E, ∀ c, σ (j c) = j (t c))
    (count : Nat.card (S →ₐ[R] Ω) + 1 = Nat.card (S →ₐ[R] E)) :
    ∃ (σ : E ≃ₐ[F] E) (f g : S →ₐ[R] E), f ≠ g ∧
      (σ.restrictScalars R).toAlgHom.comp f = g ∧
      (σ.restrictScalars R).toAlgHom.comp g = f ∧
      ∀ h : S →ₐ[R] E, h ≠ f → h ≠ g → (σ.restrictScalars R).toAlgHom.comp h = h := by
  obtain ⟨ψ,hψ⟩ := lift C (algebraMap R Ω)
  let red : C →ₐ[R] Ω := { ψ with commutes' := hψ }
  obtain ⟨_,p,hp,act⟩ := specialize (S:=S) j hj red
  obtain ⟨f,g,ne,same,sw⟩ := collision p hp count
  obtain ⟨t,ht⟩ := act f g same
  obtain ⟨σ,hσ⟩ := extendAut t
  obtain ⟨move,fix⟩ := ht (σ.restrictScalars R) hσ
  refine ⟨σ,f,g,ne,move,sw _ ?_ move fix⟩
  intro x y eq
  ext s
  exact σ.injective (DFunLike.congr_fun eq s)

end Schubert.Inertia
