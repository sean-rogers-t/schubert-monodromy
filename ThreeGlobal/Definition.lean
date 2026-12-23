module

public import ThreeBridge

/-!
# Inertia at the height-one points of an affine base

A field automorphism is inertial for a given reduction of all integral
elements if it leaves that reduction unchanged. No Schubert incidence,
monodromy group or choice of normal closure occurs in this definition.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open Module ThreePlane.Affine ThreePlane.Frame

open ThreePlane.Bridge ThreePlane.Cover ThreePlane.Trait
open AlgebraicGeometry CategoryTheory


variable {R S F E L : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Field F] [Algebra R F] [Field E] [Algebra R E] [Algebra F E]
    [Field L] [Algebra R L]

def Inertial (ψ : integralClosure R E →ₐ[R] L) (σ : E ≃ₐ[F] E) : Prop :=
  ∀ u v : integralClosure R E, (v : E) = σ (u : E) → ψ v = ψ u

/-- Reduction on all embeddings of a finite algebra through the same place. -/
def integralLift [Module.Finite R S] (f : S →ₐ[R] E) : S →ₐ[R] integralClosure R E :=
  f.codRestrict (integralClosure R E)
    (fun s => (Algebra.IsIntegral.isIntegral (R := R) s).map f)

def reduce [Module.Finite R S] (ψ : integralClosure R E →ₐ[R] L) :
    (S →ₐ[R] E) → (S →ₐ[R] L) := fun f => ψ.comp (integralLift f)

theorem reduce_lift [Module.Finite R S] (ψ : integralClosure R E →ₐ[R] L)
    (f : S →ₐ[R] integralClosure R E) :
    reduce ψ ((integralClosure R E).val.comp f) = ψ.comp f := rfl

theorem reduce_inertial [Module.Finite R S] [IsScalarTower R F E]
    {ψ : integralClosure R E →ₐ[R] L} {σ : E ≃ₐ[F] E} (hi : Inertial ψ σ)
    (f : S →ₐ[R] E) :
    reduce ψ (genericAction R S F E σ f) = reduce ψ f :=
  AlgHom.ext fun s => hi (integralLift f s) (integralLift (genericAction R S F E σ f) s) rfl

/-- All divisorial inertia elements of an affine base. The two
compatibilities say the test is over the prescribed generic point
and the closed point of its trait. -/
def divisorialInertia (R F E : Type) [CommRing R] [Field F] [Field E]
    [Algebra R E] [Algebra F E] : Set (E ≃ₐ[F] E) :=
  {σ | ∃ (b : Spec ↧R) (_ : b.asIdeal.height = 1)
      (_ : Algebra (Ring b) F) (_ : Algebra (Ring b) E)
      (_ : IsFractionRing (Ring b) F) (_ : IsScalarTower (Ring b) F E)
      (_ : point b E = Spec.map (CommRingCat.ofHom (algebraMap R E)))
      (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharZero Ω)
      (_ : Algebra (Ring b) Ω) (_ : IsLocalHom (algebraMap (Ring b) Ω))
      (ψ : integralClosure (Ring b) E →ₐ[Ring b] Ω), Inertial ψ σ}

end ThreePlane.Place
