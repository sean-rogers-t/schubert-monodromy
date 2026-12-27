module

public import ThreeGlobal.Definition

/-!
# Divisorial inertia at a fixed point of an affine base

Keep the height-one center as part of the statement, so that a change
of coordinates can track the individual divisors.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Trait AlgebraicGeometry

/-- The witnesses defining divisorial inertia over the specified center. -/
def DivisorialAt (R F E : Type) [CommRing R] [Field F] [Field E]
    [Algebra R E] [Algebra F E] (b : Spec ↧R) (σ : E ≃ₐ[F] E) : Prop :=
  ∃ (_ : b.asIdeal.height = 1)
      (_ : Algebra (Ring b) F) (_ : Algebra (Ring b) E)
      (_ : IsFractionRing (Ring b) F) (_ : IsScalarTower (Ring b) F E)
      (_ : point b E = Spec.map (CommRingCat.ofHom (algebraMap R E)))
      (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : CharZero Ω)
      (_ : Algebra (Ring b) Ω) (_ : IsLocalHom (algebraMap (Ring b) Ω))
      (ψ : integralClosure (Ring b) E →ₐ[Ring b] Ω), Inertial ψ σ

theorem mem_divisorialInertia_iff {R F E : Type} [CommRing R] [Field F] [Field E]
    [Algebra R E] [Algebra F E] {σ : E ≃ₐ[F] E} :
    σ ∈ divisorialInertia R F E ↔ ∃ b, DivisorialAt R F E b σ := Iff.rfl

end ThreePlane.Place
