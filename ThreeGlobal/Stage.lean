module

public import ThreeGlobal.Definition
public import ThreeGlobal.Place

/-!
# Simultaneous reduction along an arbitrary place

Use the normal closure to cover all geometric special points for this
particular choice of reduction. Then every inertial automorphism acts
inside the fibers of a single surjection.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open Module ThreePlane.Affine ThreePlane.Frame

open ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait
open AlgebraicGeometry CategoryTheory



variable {R S F E L X Y : Type} [CommRing R] [CommRing S] [Algebra R S]
  [Field E] [Field F] [Field L] [Algebra R L] [Algebra R F] [Algebra R E] [Algebra F E] [IsScalarTower R F E]
  [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R F]
  [IsAlgClosed L] [CharZero L] [IsAlgClosure F E] [CharZero F]
  [IsDomain S] [Module.Finite R S] [FaithfulSMul R S]

theorem specializes (ψ : integralClosure R E →ₐ[R] L)
    (ρ : (E ≃ₐ[F] E) →* Equiv.Perm X)
    (e : (S →ₐ[R] E) ≃ X) (d : (S →ₐ[R] L) ≃ Y)
    (he : ∀ σ f, e (genericAction R S F E σ f) = ρ σ (e f)) :
    ∃ p : X → Y, Function.Surjective p ∧
      ∀ σ : E ≃ₐ[F] E, Inertial ψ σ → ∀ y, p (ρ σ y) = p y := by
  have onto' : Function.Surjective (reduce (S := S) ψ) := by
    intro x
    obtain ⟨f,hf⟩ := onto R S F E L ψ x
    exact ⟨(integralClosure R E).val.comp f, (reduce_lift ψ f).trans hf⟩
  refine ⟨d ∘ reduce ψ ∘ e.symm,d.surjective.comp (onto'.comp e.symm.surjective),?_⟩
  intro σ hi y
  unfold Function.comp
  apply congrArg d
  exact (congrArg (reduce (S := S) ψ) (equivariant_symm e he σ y)).trans
    (reduce_inertial hi (e.symm y))

end ThreePlane.Place
