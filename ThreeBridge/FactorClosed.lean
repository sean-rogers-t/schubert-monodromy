module

public import ThreeBridge.ClosedAffine
public import ThreeBridge.FactorScheme

/-!
# Testing a single family on local solutions

For an affine local base we can state the factorization test using
Grassmannian planes and ordinary ring maps alone. A local test can be
nonreduced. A parameter family over one normal domain reaching all these
tests implies integrality and normality of the finite algebra.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Closed

open CategoryTheory AlgebraicGeometry IsLocalRing Schubert.Descent

variable {R D S L : Type} [CommRing R] [CommRing D] [CommRing S] [Algebra R S]
    [Field L] [Algebra R L] {n m : ℕ} {J : Rule R n} {h : Compatible J}

/-- The coordinate map and plane of a single family. Each solution over
a local test ring above the closed point must be a specialization.
No uniqueness or compatibility among the choices of g is required. -/
structure Parameter (J : Rule R n) (m : ℕ) (D : Type) [CommRing D] where
  base : R →+* D
  value : Plane D (Fin n) (Fin 0) m
  cut : J D base (rawPlane value) = ⊥
  covers : ∀ (T : Type) [CommRing T] [IsLocalRing T] (v : R →+* T) [IsLocalHom v]
    (P : Plane T (Fin n) (Fin 0) m), J T v (rawPlane P) = ⊥ →
    ∃ g : D →+* T, g.comp base = v ∧ mapPlane g value = P

namespace Parameter

variable (F : Parameter J m D) (h : Compatible J)

/-- The point of the actual closed incidence determined by the family. -/
def lift : Lifts h m F.base := (points h m F.base).symm ⟨F.value,F.cut⟩

theorem lift_plane : plane h m (F.lift h).val = F.value :=
  congrArg Subtype.val ((points h m F.base).apply_symm_apply _)

/-- Translate the plane condition into the required factorization of schemes. -/
theorem factors {T : Type} [CommRing T] [IsLocalRing T] (v : R →+* T) [IsLocalHom v]
    (x : Lifts h m v) :
    ∃ l : Spec ↧T ⟶ Spec ↧D, l ≫ (F.lift h).val = x.val := by
  obtain ⟨g,hb,hp⟩ := F.covers T v (plane h m x.val) (plane_cut h m v x)
  subst v
  have he : mapLift h m g (F.base) (F.lift h) = x := by
    apply plane_injective h m (g.comp F.base)
    change plane h m (Spec.map (CommRingCat.ofHom g) ≫ (F.lift h).val) = plane h m x.val
    rw [plane_map, F.lift_plane, hp]
  exact ⟨Spec.map (CommRingCat.ofHom g), congrArg Subtype.val he⟩

theorem factors_stalk [IsLocalRing R] (x : X h m) (hx : IsClosed ({x} : Set (X h m))) :
    ∃ l : Spec ((X h m).presheaf.stalk x) ⟶ Spec ↧D,
      l ≫ (F.lift h).val = (X h m).fromSpecStalk x := by
  let T := ((X h m).presheaf.stalk x).carrier
  let v := Spec.preimage ((X h m).fromSpecStalk x ≫ projection h m)
  have hv : Spec.map v = (X h m).fromSpecStalk x ≫ projection h m := Spec.map_preimage _
  have : IsLocalHom v.hom := by
    apply (isLocalHom_iff_comap_closedPoint _).mpr
    change Spec.map v (closedPoint T) = _
    rw [hv]
    change projection h m ((X h m).fromSpecStalk x (closedPoint T)) = closedPoint R
    exact (congrArg (projection h m) Scheme.fromSpecStalk_closedPoint).trans
      (closed_over_special h m x hx)
  exact F.factors h v.hom ⟨(X h m).fromSpecStalk x, hv.symm⟩

end Parameter

/-- Derive both ring properties from the local tests on the family. -/
theorem Model.normal_of_parameter [IsLocalRing R] [IsDomain D] [IsIntegrallyClosed D]
    (C : Model h m S) (F : Parameter J m D) :
    IsDomain S ∧ IsIntegrallyClosed S := by
  let j := (F.lift h).val
  have he : (j ≫ C.iso.inv) ≫ C.iso.hom = j := by rw [Category.assoc, C.iso.inv_hom_id,
    Category.comp_id]
  apply Factor.normal_of_mono C.iso.hom j (j ≫ C.iso.inv) he
  intro t ht
  apply F.factors_stalk h
  have ht' : IsClosed ({t} : Set (Spec ↧S)) := (t.isClosed_singleton_iff_isMaximal).mpr ht
  have hc := C.iso.hom.isClosedMap ({t} : Set (Spec ↧S)) ht'
  exact (Set.image_singleton (f := C.iso.hom) (a := t)) ▸ hc

variable (h : Compatible J) (m : ℕ)

/-- No integral-source or normal-stalk hypothesis occurs here. -/
theorem finite_normal_of_parameter [IsDomain R] [IsDiscreteValuationRing R]
    [IsAlgClosed L] [IsLocalHom (algebraMap R L)] [Surjective (projection h m)]
    [IsDomain D] [IsIntegrallyClosed D] (F : Parameter J m D)
    (hf : Finite {P : Plane L (Fin n) (Fin 0) m // J L (algebraMap R L) (rawPlane P) = ⊥}) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S),
      Module.Finite R S ∧ Module.Free R S ∧ FaithfulSMul R S ∧
      IsDomain S ∧ IsIntegrallyClosed S ∧ Nonempty (Model h m S) := by
  have := finite_of_special h m hf
  have : IsAffine (X h m) := isAffine_of_isAffineHom (projection h m)
  let i := (X h m).isoSpec.symm
  let u := Spec.preimage (i.hom ≫ projection h m)
  let S := Γ(X h m, ⊤)
  have hu : Spec.map u = i.hom ≫ projection h m := Spec.map_preimage _
  let : Algebra R S := u.hom.toAlgebra
  let C : Model h m S := ⟨i,hu.symm⟩
  have hfin : Module.Finite R S := by
    apply (IsFinite.SpecMap_iff u).mp
    rw [hu]
    infer_instance
  obtain ⟨dom, hn⟩ := C.normal_of_parameter F
  have faith := C.faithful
  have : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨S, inferInstance, inferInstance, hfin, Module.free_of_finite_type_torsion_free',
    faith, dom, hn, ⟨C⟩⟩

end ThreePlane.Closed
