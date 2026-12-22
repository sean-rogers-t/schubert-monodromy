module

public import Schubert.ProperOpen
public import Schubert.ClosedFiber
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! # The maximal finite open tested by geometric lifts

A field-valued point lies in the maximal finite open of a proper morphism
if and only if its geometric fiber has finitely many geometric points.
All original scheme structures are retained when restricting the map.
-/

noncomputable section
namespace Schubert.ProperOpen
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] {K : Type u} [Field K]

/-- Over any field the pullback along a point has finite underlying space
exactly when the point lies in the maximal finite open. -/
theorem mem_iff_finite_pullback (y : Spec ↧K ⟶ Y) :
    y (IsLocalRing.closedPoint K) ∈ finiteOpen f ↔
      Finite (↑(pullback f y) : Type u) := by
  change IsLocalRing.closedPoint K ∈ y ⁻¹ᵁ finiteOpen f ↔ _
  erw [← finiteOpen_pullback, mem_finiteOpen]
  constructor
  · intro h
    exact Set.finite_univ_iff.mp (h.subset (fun _ _ =>
      Subsingleton.elim (α := PrimeSpectrum K) _ _))
  · intro fin
    exact Set.toFinite _

/-- The criterion over an algebraically closed field in terms of actual lifts. -/
theorem mem_iff_finite_lifts [IsAlgClosed K] (y : Spec ↧K ⟶ Y) :
    y (IsLocalRing.closedPoint K) ∈ finiteOpen f ↔
      Finite {x : Spec ↧K ⟶ X // x ≫ f = y} :=
  (mem_iff_finite_pullback f y).trans (finite_lifts_iff f y).symm

/-- The same criterion over an arbitrary field after extension to its algebraic closure. -/
theorem mem_iff_finite_geometric (y : Spec ↧K ⟶ Y) :
    y (IsLocalRing.closedPoint K) ∈ finiteOpen f ↔
      Finite {x : Spec ↧(AlgebraicClosure K) ⟶ X //
        x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ y} := by
  erw [← mem_iff_finite_lifts, Scheme.Hom.comp_apply]
  have eq : Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
      (IsLocalRing.closedPoint (AlgebraicClosure K)) = IsLocalRing.closedPoint K :=
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  erw [eq]

end Schubert.ProperOpen
