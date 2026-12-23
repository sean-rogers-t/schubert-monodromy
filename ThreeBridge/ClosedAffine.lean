module

public import ThreeBridge.ClosedProper
public import ThreeBridge.ClosedTests
public import ThreeBridge.Finiteness
public import ThreeBridge.TraitFiber

/-!
# The finite algebra of a closed incidence over a DVR

Properness and finiteness of the geometric special solution set give
finiteness over the local base. The resulting affine presentation is over
the original ring R. There is no change of coordinates on the base.
Normality is needed only at closed points of the total space.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Closed

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Schubert.Descent

variable {R S L : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Field L] [Algebra R L] {n m : ℕ} {J : Rule R n} {h : Compatible J}

namespace Model

variable (C : Model h m S)

include C in
theorem faithful [IsDomain R] [Surjective (projection h m)] : FaithfulSMul R S := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have : Surjective g := MorphismProperty.of_isPullback C.pb inferInstance
  obtain ⟨t,ht⟩ := g.surjective ⟨⊥,inferInstance⟩
  apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
  rw [RingHom.injective_iff_ker_eq_bot]
  apply bot_unique
  intro x hx
  have e : Ideal.comap (algebraMap R S) t.asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal ht
  rw [← e]
  change algebraMap R S x ∈ t.asIdeal
  exact (show algebraMap R S x = 0 from hx).symm ▸ t.asIdeal.zero_mem

include C in
theorem normal [IsDomain S] (hn : ∀ x : X h m, IsClosed ({x} : Set (X h m)) →
    IsIntegrallyClosed ((X h m).presheaf.stalk x)) :
    IsIntegrallyClosed S := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  let t : Spec ↧S := ⟨p, hp.isPrime⟩
  have ht : IsClosed ({t} : Set (Spec ↧S)) := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hp
  have hx : IsClosed ({C.iso.hom t} : Set (X h m)) := by
    have hcl := C.iso.hom.isClosedMap ({t} : Set (Spec ↧S)) ht
    rw [Set.image_singleton] at hcl
    exact hcl
  have := hn (C.iso.hom t) hx
  have : IsIso (C.iso.hom.stalkMap t) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := C.iso.hom)).mp inferInstance).2 t
  let e := asIso (C.iso.hom.stalkMap t) ≪≫ Spec.stalkIso ↧S t
  exact IsIntegrallyClosed.of_equiv e.commRingCatIsoToRingEquiv

open scoped TensorProduct

variable {A B D : Type} [CommRing D] [Algebra R D]
  [CommRing A] [CommRing B] [Algebra D A] [Algebra D B]

/-- The whole tensor algebra represents scheme lifts on any coefficient algebra. -/
def fiberLifts (D : Type) [CommRing D] [Algebra R D]
    (A : Type) [CommRing A] [Algebra D A] :
    (D ⊗[R] S →ₐ[D] A) ≃ Trait.FiberLift (projection h m)
      (Spec.map (CommRingCat.ofHom (algebraMap R D))) A := by
  letI : Algebra R A := ((algebraMap D A).comp (algebraMap R D)).toAlgebra
  haveI : IsScalarTower R D A := IsScalarTower.of_algebraMap_eq' rfl
  refine (AlgHom.liftEquiv R D S A).symm.trans (Trait.liftsOfPullback C.pb ?_)
  change Spec.map (CommRingCat.ofHom ((algebraMap D A).comp (algebraMap R D))) ≫ 𝟙 _ = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.comp_id]

theorem fiberLifts_comp (g : A →ₐ[D] B) (φ : D ⊗[R] S →ₐ[D] A) :
    C.fiberLifts D B (g.comp φ) = Trait.FiberLift.map g (C.fiberLifts D A φ) := by
  let r : S →+* A := φ.toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := R) (A := D) (B := S)).toRingHom
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom (g.toRingHom.comp r)) ≫ C.iso.hom =
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom r) ≫ C.iso.hom
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

end Model

variable (h : Compatible J) (m : ℕ)

/-- A single solution over a field containing the domain R puts the
generic point in the image. Properness then supplies surjectivity. -/
theorem surjective_of_lift [IsDomain R] {E : Type} [Field E] [Algebra R E]
    (inj : Function.Injective (algebraMap R E)) (x : Lifts h m (algebraMap R E)) :
    Surjective (projection h m) := by
  have hb : (⊥ : PrimeSpectrum R) ∈ Set.range (projection h m) := by
    refine ⟨x.val (closedPoint E), ?_⟩
    change (x.val ≫ projection h m) (closedPoint E) = _
    rw [x.property]
    change PrimeSpectrum.comap (algebraMap R E) (closedPoint E) = _
    rw [Subsingleton.elim (closedPoint E) (⊥ : PrimeSpectrum E)]
    apply PrimeSpectrum.ext
    exact (RingHom.injective_iff_ker_eq_bot _).mp inj
  refine ⟨fun y => ?_⟩
  have hspec : (⊥ : PrimeSpectrum R) ⤳ y :=
    (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  exact hspec.mem_closed (projection h m).isClosedMap.isClosed_range hb

/-- Properness maps closed points into the special fibre. -/
theorem closed_over_special [IsLocalRing R] (x : X h m)
    (hx : IsClosed ({x} : Set (X h m))) :
    projection h m x = closedPoint R := by
  have hc : IsClosed ({projection h m x} : Set (Spec ↧R)) := by
    rw [← Set.image_singleton]
    exact (projection h m).isClosedMap _ hx
  exact (Set.mem_singleton_iff.mp ((specializes_closedPoint (projection h m x)).mem_closed
    hc (Set.mem_singleton _))).symm

/-- A finite number of actual planes satisfying the equations at the
geometric closed point supplies finiteness of the whole morphism. -/
theorem finite_of_special [IsLocalRing R] [IsAlgClosed L] [IsLocalHom (algebraMap R L)]
    (hf : Finite {P : Plane L (Fin n) (Fin 0) m //
      J L (algebraMap R L) (rawPlane P) = ⊥}) :
    IsFinite (projection h m) :=
  (Trait.isFinite_local_iff_finite_lifts (projection h m) (algebraMap R L)).mpr
    ((points h m (algebraMap R L)).finite_iff.mpr hf)

/-- The whole closed incidence over an affine base is affine if the
projection is finite. This is a presentation over R itself. -/
theorem affine [IsFinite (projection h m)] [IsIntegral (X h m)] :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S),
      Module.Finite R S ∧ IsDomain S ∧ Nonempty (Model h m S) := by
  have : IsAffine (X h m) := isAffine_of_isAffineHom (projection h m)
  let i := (X h m).isoSpec.symm
  let u := Spec.preimage (i.hom ≫ projection h m)
  let S := Γ(X h m, ⊤)
  have hu : Spec.map u = i.hom ≫ projection h m := Spec.map_preimage _
  let : Algebra R S := u.hom.toAlgebra
  refine ⟨S, inferInstance, inferInstance, ?_, inferInstance, ⟨⟨i,hu.symm⟩⟩⟩
  apply (IsFinite.SpecMap_iff u).mp
  rw [hu]
  infer_instance

variable [IsDomain R] [IsDiscreteValuationRing R]
    [IsIntegral (X h m)] [Surjective (projection h m)]

/-- A finite normal domain over the original DVR, with its isomorphism
over the base to the entire incidence. -/
theorem finite_normal_model [IsAlgClosed L] [IsLocalHom (algebraMap R L)]
    (hf : Finite {P : Plane L (Fin n) (Fin 0) m //
      J L (algebraMap R L) (rawPlane P) = ⊥})
    (hn : ∀ x : X h m, IsClosed ({x} : Set (X h m)) →
      IsIntegrallyClosed ((X h m).presheaf.stalk x)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S),
      Module.Finite R S ∧ Module.Free R S ∧ FaithfulSMul R S ∧
      IsDomain S ∧ IsIntegrallyClosed S ∧ Nonempty (Model h m S) := by
  have := finite_of_special h m hf
  obtain ⟨S, _, _, hfin, dom, ⟨C⟩⟩ := affine h m
  have faith := C.faithful
  have : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨S, inferInstance, inferInstance, hfin, Module.free_of_finite_type_torsion_free',
    faith, dom, C.normal hn, ⟨C⟩⟩

end ThreePlane.Closed
