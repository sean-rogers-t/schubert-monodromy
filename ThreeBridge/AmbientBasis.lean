module

public import ThreeBridge.Incidence

/-!
# Change of coordinates over a coefficient algebra

The map from the basis adapted to a splitting to the original ambient basis
remains a linear equivalence after every change of scalars. The proof tests
both compositions on vectors coming from the base field. It applies to
nonreduced algebras.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module ThreePlane.Affine ThreePlane.Frame

variable {L A B I J S ι : Type*} [Field L] [CommRing A] [CommRing B]
  [Algebra L A] [Algebra L B] {n m k : ℕ}

/-- Evaluate a functional on a vector in the original ambient coordinates. -/
def ambientRead (φ : Dual L (Fin n → L)) (A : Type*) [CommRing A] [Algebra L A] :
    (Fin n → A) →ₗ[A] A :=
  ∑ i, algebraMap L A (φ (Pi.single i 1)) • (LinearMap.proj i : (Fin n → A) →ₗ[A] A)

theorem ambientRead_apply (φ : Dual L (Fin n → L)) (x : Fin n → A) :
    ambientRead φ A x = ∑ i, algebraMap L A (φ (Pi.single i 1)) * x i := by
  simp [ambientRead, LinearMap.sum_apply, Algebra.smul_def]

theorem ambientRead_map (φ : Dual L (Fin n → L)) (x : Fin n → A) (f : A →ₐ[L] B) :
    ambientRead φ B (f ∘ x) = f (ambientRead φ A x) := by
  simp [ambientRead_apply, map_sum, f.commutes]

theorem ambientRead_field (φ : Dual L (Fin n → L)) (x : Fin n → L) :
    ambientRead φ L x = φ x := by
  have h := congrArg φ ((Pi.basisFun L (Fin n)).sum_repr x)
  rw [map_sum] at h
  rw [ambientRead_apply]
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply, map_smul, smul_eq_mul, mul_comm,
    Algebra.algebraMap_self_apply] using h

theorem ext_of_constants (L : Type*) [Field L] [Algebra L A] [Fintype I]
    {M : Type*} [AddCommMonoid M] [Module A M] {f g : (I → A) →ₗ[A] M}
    (h : ∀ x : I → L, f (Algebra.ofId L A ∘ x) = g (Algebra.ofId L A ∘ x)) : f = g := by
  classical
  apply (Pi.basisFun A I).ext
  intro i
  have he : Pi.basisFun A I i = Algebra.ofId L A ∘ Pi.basisFun L I i := by
    funext j
    simp [Pi.basisFun_apply, Pi.single_apply, apply_ite (Algebra.ofId L A)]
  rw [he, h]

variable [Fintype J] [Fintype S] {H : Submodule L (Fin n → L)}
  (p : Retraction H) (q : Basis S L p.p.ker) (c : Basis J L H)

def synthA (A : Type*) [CommRing A] [Algebra L A] :
    ((J ⊕ S) → A) →ₗ[A] (Fin n → A) :=
  LinearMap.pi fun i => read p q c (LinearMap.proj i) A

theorem synthA_map (x : J ⊕ S → A) (f : A →ₐ[L] B) :
    synthA p q c B (f ∘ x) = f ∘ synthA p q c A x :=
  funext fun i => read_map p q c (LinearMap.proj i) x f

theorem synthA_field (x : J ⊕ S → L) : synthA p q c L x = synth p q c x :=
  funext fun i => read_field p q c (LinearMap.proj i) x

def synthFieldEquiv : ((J ⊕ S) → L) ≃ₗ[L] (Fin n → L) :=
  LinearEquiv.ofBijective (synth p q c) ⟨synth_inj p q c, synth_surj p q c⟩

def analyzeA (A : Type*) [CommRing A] [Algebra L A] :
    (Fin n → A) →ₗ[A] ((J ⊕ S) → A) :=
  LinearMap.pi fun i => ambientRead
    ((LinearMap.proj i).comp (synthFieldEquiv p q c).symm.toLinearMap) A

theorem analyzeA_map (x : Fin n → A) (f : A →ₐ[L] B) :
    analyzeA p q c B (f ∘ x) = f ∘ analyzeA p q c A x :=
  funext fun i => ambientRead_map
    ((LinearMap.proj i).comp (synthFieldEquiv p q c).symm.toLinearMap) x f

theorem analyzeA_field (x : Fin n → L) :
    analyzeA p q c L x = (synthFieldEquiv p q c).symm x :=
  funext fun i => ambientRead_field
    ((LinearMap.proj i).comp (synthFieldEquiv p q c).symm.toLinearMap) x

/-- From the splitting coordinates to the fixed ambient basis. -/
def synthEquiv (A : Type*) [CommRing A] [Algebra L A] :
    ((J ⊕ S) → A) ≃ₗ[A] (Fin n → A) := by
  refine LinearEquiv.ofLinearMap (synthA p q c A) (analyzeA p q c A) ?_ ?_
  · apply ext_of_constants L
    intro x
    rw [LinearMap.comp_apply, analyzeA_map, synthA_map, analyzeA_field, synthA_field,
      LinearMap.id_apply]
    exact congrArg (fun z => Algebra.ofId L A ∘ z) ((synthFieldEquiv p q c).apply_symm_apply x)
  · apply ext_of_constants L
    intro x
    rw [LinearMap.comp_apply, synthA_map, analyzeA_map, synthA_field, analyzeA_field,
      LinearMap.id_apply]
    exact congrArg (fun z => Algebra.ofId L A ∘ z) ((synthFieldEquiv p q c).symm_apply_apply x)

theorem ambientRead_synthA (φ : Dual L (Fin n → L)) (x : J ⊕ S → A) :
    ambientRead φ A (synthA p q c A x) = read p q c φ A x := by
  suffices h : (ambientRead φ A).comp (synthA p q c A) = read p q c φ A from
    LinearMap.congr_fun h x
  apply ext_of_constants L
  intro y
  rw [LinearMap.comp_apply, synthA_map, ambientRead_map, read_map, ambientRead_field,
    synthA_field, read_field]

theorem synthA_span (W : Submodule A ((J ⊕ S) → A)) (f : A →ₐ[L] B) :
    (Submodule.span B ((fun x : J ⊕ S → A => f ∘ x) '' (W : Set (J ⊕ S → A)))).map
      (synthA p q c B) =
    Submodule.span B ((fun y : Fin n → A => f ∘ y) ''
      (W.map (synthA p q c A) : Set (Fin n → A))) := by
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  simp_rw [synthA_map]

theorem synthA_fiber (W : Submodule A ((J ⊕ S) → A)) (f : A →ₐ[L] L) :
    finrank L (fiberPlane (W.map (synthA p q c A)) f) = finrank L (fiberPlane W f) := by
  unfold fiberPlane
  rw [← synthA_span]
  exact (synthEquiv p q c L).finrank_map_eq _

theorem synthA_split (W : Submodule A ((J ⊕ S) → A)) :
    (∃ W', IsCompl W W') ↔ ∃ W', IsCompl (W.map (synthA p q c A)) W' := by
  let e := Submodule.orderIsoMapComap (synthEquiv p q c A)
  constructor
  · rintro ⟨V, hV⟩
    exact ⟨e V, e.isCompl_iff.mp hV⟩
  · rintro ⟨V, hV⟩
    obtain ⟨U, rfl⟩ := e.surjective V
    exact ⟨U, e.isCompl_iff.mpr hV⟩

end ThreePlane.Bridge

