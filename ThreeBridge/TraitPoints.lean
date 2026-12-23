module

public import ThreeBridge.TraitFiber

/-!
# Generic and special tests on the trait

The canonical algebra from the base stalk to the function field recovers
the generic point of the original scheme. A local map to a field instead
lands at the chosen point of the base. These identifications connect the
two kinds of affine tests to the same morphism.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Trait

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}

/-- Every local test into the trait lies over its specified point. -/
theorem point_closed (b : Y) (L : Type u) [Field L] [Algebra (Ring b) L]
    [IsLocalHom (algebraMap (Ring b) L)] :
    point b L (closedPoint L) = b := by
  change Y.fromSpecStalk b (PrimeSpectrum.comap (algebraMap (Ring b) L) (closedPoint L)) = b
  rw [comap_closedPoint (algebraMap (Ring b) L)]
  exact Scheme.fromSpecStalk_closedPoint

variable [IsIntegral Y]

/-- The point over the function field is independent of the chosen trait. -/
theorem point_generic (b : Y) :
    point b Y.functionField = Y.fromSpecStalk (genericPoint Y) :=
  Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes b)

/-- Postcomposing the algebra map with a function-field extension gives
the corresponding extension of the generic point. -/
theorem point_generic_field (b : Y) (E : Type u) [CommRing E]
    [Algebra Y.functionField E] [Algebra (Ring b) E] [IsScalarTower (Ring b) Y.functionField E] :
    point b E = Spec.map (CommRingCat.ofHom (algebraMap Y.functionField E)) ≫
      Y.fromSpecStalk (genericPoint Y) := by
  rw [← point_generic b]
  unfold point
  rw [IsScalarTower.algebraMap_eq (Ring b) Y.functionField E, CommRingCat.ofHom_comp,
    Spec.map_comp, Category.assoc]

end ThreePlane.Trait
