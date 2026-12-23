module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Finiteness over a local base from geometric lifts

For a proper morphism it suffices to count lifts over one algebraically
closed extension of the residue field of the closed point. The field need
not be algebraic over the residue field. The criterion applies to the
entire scheme over the local base and keeps all nilpotents.

The closed-point argument is adapted from Schubert.ClosedFiber. We apply
the neighborhood theorem directly over the local ring.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Trait

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u
variable {X Y Z T : Scheme.{u}}

/-- Pulling back the family and then lifting a test map gives exactly
the lifts of the composite test map. -/
def baseChangeLifts (f : X ⟶ Y) (r : Z ⟶ Y) (v : T ⟶ Z) :
    {p : T ⟶ pullback f r // p ≫ pullback.snd f r = v} ≃
      {x : T ⟶ X // x ≫ f = v ≫ r} where
  toFun p := ⟨p.val ≫ pullback.fst f r, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, p.property]⟩
  invFun x := ⟨pullback.lift x.val v x.property, pullback.lift_snd _ _ _⟩
  left_inv p := Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans p.property.symm))
  right_inv x := Subtype.ext (pullback.lift_fst _ _ _)

variable {L : Type u} [Field L] [IsAlgClosed L]

/-- The geometric lifts are the closed points of the schematic pullback. -/
def geometricLifts (f : X ⟶ Y) [LocallyOfFiniteType f] (v : Spec ↧L ⟶ Y) :
    {x : Spec ↧L ⟶ X // x ≫ f = v} ≃ closedPoints ↥(pullback f v) := by
  have e := baseChangeLifts f v (𝟙 _)
  rw [Category.id_comp] at e
  exact e.symm.trans (pointEquivClosedPoint (pullback.snd f v))

/-- Over an algebraically closed field a locally finite type scheme with
finitely many closed points has finite support. -/
theorem finite_geometric_support_iff (f : X ⟶ Y) [LocallyOfFiniteType f] (v : Spec ↧L ⟶ Y) :
    Finite (↥(pullback f v)) ↔ Finite {x : Spec ↧L ⟶ X // x ≫ f = v} := by
  rw [(geometricLifts f v).finite_iff]
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ?_⟩
  have : JacobsonSpace ↥(pullback f v) := LocallyOfFiniteType.jacobsonSpace (pullback.snd f v)
  have hf := Set.finite_coe_iff.mp h
  have he : closedPoints ↥(pullback f v) = Set.univ := by
    rw [← Set.univ_subset_iff, ← closure_closedPoints, closure_subset_iff_isClosed,
      ← (closedPoints _).biUnion_of_singleton]
    exact hf.isClosed_biUnion fun _ ↦ id
  exact Set.finite_univ_iff.mp (he ▸ hf)

/-- The underlying fiber is the image of the geometric pullback. -/
theorem finite_preimage_of_finite_lifts (f : X ⟶ Y) [LocallyOfFiniteType f]
    (v : Spec ↧L ⟶ Y) (h : Finite {x : Spec ↧L ⟶ X // x ≫ f = v}) :
    (f ⁻¹' {v (closedPoint L)}).Finite := by
  have := (finite_geometric_support_iff f v).mpr h
  apply (Set.finite_range (pullback.fst f v)).subset
  intro x hx
  rw [Scheme.Pullback.range_fst]
  exact ⟨closedPoint L, (show f x = v (closedPoint L) from hx).symm⟩

variable {R : Type u} [CommRing R] [IsLocalRing R]

set_option backward.isDefEq.respectTransparency.types false in
/-- The proper morphism over a local base is finite iff there are finitely
many lifts above the specified geometric closed point. -/
theorem isFinite_local_iff_finite_lifts (g : X ⟶ Spec ↧R) [IsProper g]
    (i : R →+* L) [IsLocalHom i] :
    IsFinite g ↔
      Finite {x : Spec ↧L ⟶ X // x ≫ g = Spec.map (CommRingCat.ofHom i)} := by
  let v := Spec.map (CommRingCat.ofHom i)
  constructor
  · intro hg
    apply (finite_geometric_support_iff g v).mp
    have hf := (pullback.snd g v).finite_preimage_singleton (closedPoint L)
    exact Set.finite_univ_iff.mp (hf.subset fun _ _ ↦
      Subsingleton.elim (α := PrimeSpectrum L) _ _)
  · intro h
    have hf := finite_preimage_of_finite_lifts g v h
    have he : v (closedPoint L) = closedPoint R := comap_closedPoint i
    rw [he] at hf
    obtain ⟨U, hU, hfin⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton
      g (closedPoint R) hf
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsFinite) (f := g)
    intro x
    exact ⟨U, (specializes_closedPoint x).mem_open U.isOpen hU, hfin⟩

/-- Pullback to any local test base. -/
theorem isFinite_pullback_iff_finite_lifts (f : X ⟶ Y) [IsProper f]
    (r : Spec ↧R ⟶ Y) (i : R →+* L) [IsLocalHom i] :
    IsFinite (pullback.snd f r) ↔
      Finite {x : Spec ↧L ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom i) ≫ r} :=
  (isFinite_local_iff_finite_lifts (pullback.snd f r) i).trans
    (baseChangeLifts f r (Spec.map (CommRingCat.ofHom i))).finite_iff

/-- In particular this supplies the finiteness required for the affine
model over a stalk, without a DVR hypothesis. -/
theorem isFinite_stalk_of_finite_lifts (f : X ⟶ Y) [IsProper f] (b : Y)
    [Algebra (Y.presheaf.stalk b).carrier L]
    [IsLocalHom (algebraMap (Y.presheaf.stalk b).carrier L)]
    (h : Finite {x : Spec ↧L ⟶ X // x ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk b).carrier L)) ≫
        Y.fromSpecStalk b}) :
    IsFinite (pullback.snd f (Y.fromSpecStalk b)) := by
  exact (@isFinite_pullback_iff_finite_lifts X Y L _ _ (Y.presheaf.stalk b).carrier _
    (Y.toLocallyRingedSpace.isLocalRing b) f _ (Y.fromSpecStalk b)
    (algebraMap (Y.presheaf.stalk b).carrier L) _).mpr h

end ThreePlane.Trait
