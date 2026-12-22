module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

@[expose] public section

/-! # Geometric points and the support of a fiber

Pullback identifies lifts with sections over the field. Over an
algebraically closed field the sections are the closed points of the
fiber. In a Jacobson space finitely many closed points exhaust the
space. This proof concerns finiteness and preserves the original fiber
scheme throughout.
-/

noncomputable section
namespace Schubert.ProperOpen
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {X Y T : Scheme.{u}} (f : X ⟶ Y)

/-- Identify lifts of a test point with sections of the pullback. -/
def liftSectionEquiv (y : T ⟶ Y) :
    {x : T ⟶ X // x ≫ f = y} ≃
      {p : T ⟶ pullback f y // p ≫ pullback.snd f y = 𝟙 T} where
  toFun x := ⟨pullback.lift x.val (𝟙 T) (by rw [x.property, Category.id_comp]),
    pullback.lift_snd _ _ _⟩
  invFun p := ⟨p.val ≫ pullback.fst f y, by
    rw [Category.assoc,pullback.condition,← Category.assoc,p.property,Category.id_comp]⟩
  left_inv x := Subtype.ext (pullback.lift_fst _ _ _)
  right_inv p := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans p.property.symm

variable {K : Type u} [Field K] [IsAlgClosed K] [LocallyOfFiniteType f]

/-- Geometric lifts are the closed points of the fiber. -/
def liftsEquivClosedPoints (y : Spec ↧K ⟶ Y) :
    {x : Spec ↧K ⟶ X // x ≫ f = y} ≃ closedPoints ↥(pullback f y) :=
  (liftSectionEquiv f y).trans (pointEquivClosedPoint (pullback.snd f y))

/-- A geometric fiber of a locally finite type morphism has finite
support if and only if there are finitely many lifts of its base point. -/
theorem finite_lifts_iff (y : Spec ↧K ⟶ Y) :
    Finite {x : Spec ↧K ⟶ X // x ≫ f = y} ↔ Finite (↑(pullback f y) : Type u) := by
  let e := liftsEquivClosedPoints f y
  constructor
  · intro fin
    have : JacobsonSpace ↥(pullback f y) := LocallyOfFiniteType.jacobsonSpace (pullback.snd f y)
    have h : (closedPoints ↥(pullback f y)).Finite :=
      Set.finite_coe_iff.mp (Finite.of_equiv _ e)
    have eq : closedPoints ↥(pullback f y) = Set.univ := by
      rw [← Set.univ_subset_iff, ← closure_closedPoints,
        closure_subset_iff_isClosed, ← (closedPoints _).biUnion_of_singleton]
      exact h.isClosed_biUnion fun _ => id
    exact Set.finite_univ_iff.mp (eq ▸ h)
  · intro fin
    exact Finite.of_equiv _ e.symm

end Schubert.ProperOpen
