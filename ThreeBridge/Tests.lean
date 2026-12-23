module

public import ThreeBridge.Parameter
public import ThreeBridge.PackedCell

/-!
A test on matrices over local rings above one height-one point gives a
simultaneous parameter scheme for the whole incidence above that point.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame


open Cover AlgebraicGeometry CategoryTheory ThreePlane.Trait MvPolynomial
open Schubert.Descent IsLocalRing

variable {R D K L ι : Type} [CommRing R] [CommRing D] [Field K] [Field L]
    {n k m : ℕ} {a : ι → Fin k → ℕ}

theorem trait_lift (u : R →+* D) (b : Spec ↧R)
    (hu : ∀ s : R, s ∉ b.asIdeal → IsUnit (u s)) :
    ∃ l : Spec ↧D ⟶ Spec ((Spec ↧R).presheaf.stalk b),
      Spec.map (CommRingCat.ofHom u) = l ≫ (Spec ↧R).fromSpecStalk b := by
  let p : PrimeSpectrum R := b
  let : Algebra R (Ring b) := StructureSheaf.stalkAlgebra R p
  have : IsLocalization.AtPrime (Ring b) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  have hv (s : p.asIdeal.primeCompl) : IsUnit (u s.val) := hu _ s.property
  let l : Ring b →+* D := IsLocalization.lift hv
  have he : l.comp (algebraMap R (Ring b)) = u := IsLocalization.lift_comp hv
  refine ⟨Spec.map (CommRingCat.ofHom l), ?_⟩
  rw [Spec.fromSpecStalk_eq']
  change _ = Spec.map (CommRingCat.ofHom l) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (Ring b)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, he]

theorem parametrized_of_planes [IsDomain D] [IsIntegrallyClosed D]
    (M : ArrayRows ι k n R) (b : Spec ↧R)
    (u : R →+* D) (P : Plane D (Fin n) (Fin 0) m)
    (hu : ∀ s : R, s ∉ b.asIdeal → IsUnit (u s))
    (hc : RowCuts (baseRows M u) (Grass.raw P))
    (covers : ∀ (A : Type) [CommRing A] [IsLocalRing A] (v : R →+* A),
      RingHom.ker ((residue A).comp v) = b.asIdeal →
      ∀ Q : Plane A (Fin n) (Fin 0) m, RowCuts (baseRows M v) (Grass.raw Q) →
        ∃ f : D →+* A, f.comp u = v ∧ mapPlane f P = Q) :
    Parametrized (projection M m) b := by
  let h : Closed.Compatible (rule M) := compatible M
  let j := (Closed.points h m u).symm ⟨P, (equations_bot _ _).mpr hc⟩
  have hj : Closed.plane h m j.val = P :=
    congrArg Subtype.val ((Closed.points h m u).apply_symm_apply _)
  obtain ⟨r,hr⟩ := trait_lift u b hu
  refine ⟨D, inferInstance, inferInstance, inferInstance, j.val, r, j.property.trans hr, ?_⟩
  intro x hx
  let A := ((family M m).presheaf.stalk x).carrier
  let v := Spec.preimage ((family M m).fromSpecStalk x ≫ projection M m)
  have hv : Spec.map v = (family M m).fromSpecStalk x ≫ projection M m := Spec.map_preimage _
  have he : Spec.map v (closedPoint A) = b := by
    rw [hv]
    exact (congrArg (projection M m) Scheme.fromSpecStalk_closedPoint).trans hx
  have hk : RingHom.ker ((residue A).comp v.hom) = b.asIdeal := by
    rw [← he]
    change _ = (maximalIdeal A).comap v.hom
    ext t
    rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff, Ideal.mem_comap]
  let w : Closed.Lifts h m v.hom := ⟨(family M m).fromSpecStalk x, hv.symm⟩
  obtain ⟨f,hf,hp⟩ := covers A v.hom hk (Closed.plane h m w.val)
    ((equations_bot _ _).mp (Closed.plane_cut h m v.hom w))
  refine ⟨Spec.map (CommRingCat.ofHom f), ?_⟩
  have hh : (Spec.map (CommRingCat.ofHom f) ≫ j.val) ≫ projection M m =
      Spec.map (CommRingCat.ofHom v.hom) := by
    rw [Category.assoc, show j.val ≫ projection M m = _ from j.property,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, hf]
  have hw : (⟨_,hh⟩ : Closed.Lifts h m v.hom) = w := by
      apply Closed.plane_injective h m v.hom
      change Closed.plane h m (Spec.map (CommRingCat.ofHom f) ≫ j.val) = Closed.plane h m w.val
      rw [Closed.plane_map, hj, hp]
  exact congrArg Subtype.val hw

end ThreePlane.Bridge
