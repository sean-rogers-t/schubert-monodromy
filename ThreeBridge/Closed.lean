module

public import Schubert.AtlasGrassmannian
public import Schubert.ClosedRule

/-!
# A closed incidence scheme over an affine base

An ideal rule on submodules, compatible with every change of scalars,
cuts out a closed subscheme in the product of the base with the actual
Grassmannian. The Grassmannian index m is the rank of the quotient.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Closed

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schubert.Descent Schubert.Atlas

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {n m : ℕ}

/-- Equations that may depend on the base point and on the plane. -/
abbrev Rule (R : Type) [CommRing R] (n : ℕ) :=
  ∀ (A : Type) [CommRing A], (R →+* A) → Submodule A (Fin n → A) → Ideal A

/-- The ideal itself commutes with base change, including nonflat maps. -/
def Compatible (J : Rule R n) : Prop :=
  ∀ {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (ψ : R →+* A) (W : Submodule A (Fin n → A)),
    Ideal.map g (J A ψ W) =
      J B (g.comp ψ) (Submodule.span B ((fun v : Fin n → A ↦ g ∘ v) '' (W : Set (Fin n → A))))

/-- Drop the empty second block in the ambient product. -/
abbrev rawPlane (P : Plane A (Fin n) (Fin 0) m) : Submodule A (Fin n → A) :=
  P.toSubmodule.map (LinearMap.fst A (Fin n → A) (Fin 0 → A))

theorem rawPlane_map (g : A →+* B) (P : Plane A (Fin n) (Fin 0) m) :
    rawPlane (mapPlane g P) =
      Submodule.span B ((fun v : Fin n → A ↦ g ∘ v) '' (rawPlane P : Set (Fin n → A))) := by
  change (Submodule.span B
      (mapAmbient (α := Fin n) (β := Fin 0) g '' (P.toSubmodule : Set _))).map
      (LinearMap.fst B (Fin n → B) (Fin 0 → B)) = _
  rw [Submodule.map_span, Set.image_image]
  change _ = Submodule.span B ((fun v : Fin n → A ↦ g ∘ v) ''
    ((LinearMap.fst A (Fin n → A) (Fin 0 → A)) '' (P.toSubmodule : Set _)))
  rw [Set.image_image]
  rfl

abbrev Ambient (R : Type) [CommRing R] (n m : ℕ) : Scheme.{0} :=
  (Spec ↧R) ⨯ Grass (Fin n) (Fin 0) m

/-- Evaluation of the affine equations on a test of the ambient product. -/
def equations (J : Rule R n) (m : ℕ) (T : CommRingCat.{0})
    (x : Spec T ⟶ Ambient R n m) : Ideal T :=
  J T (Spec.preimage (x ≫ prod.fst)).hom
    (rawPlane (grassPoints (Fin n) (Fin 0) m T (x ≫ prod.snd)))

variable {J : Rule R n} (h : Compatible J) (m : ℕ)

include h in
theorem equations_map {T U : CommRingCat.{0}} (g : T ⟶ U) (x : Spec T ⟶ Ambient R n m) :
    Ideal.map g.hom (equations J m T x) = equations J m U (Spec.map g ≫ x) := by
  unfold equations
  rw [h, Category.assoc, Category.assoc, grassPoints_natural, rawPlane_map,
    Spec.preimage_comp, Spec.preimage_map]
  rfl

include h in
theorem closed :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ Ambient R n m), IsClosedImmersion i ∧
      ∀ (T : CommRingCat.{0}) (x : Spec T ⟶ Ambient R n m),
        (∃ z : Spec T ⟶ Z, z ≫ i = x) ↔ equations J m T x = ⊥ :=
  Schubert.Global.closed_rule _ _ (equations_map h m)

/-- The closed subscheme determined by the ideal rule. -/
def X : Scheme.{0} := (closed h m).choose

def inclusion : X h m ⟶ Ambient R n m := (closed h m).choose_spec.choose

instance inclusion_closed : IsClosedImmersion (inclusion h m) :=
  (closed h m).choose_spec.choose_spec.1

theorem lift_iff (x : Spec ↧A ⟶ Ambient R n m) :
    (∃ z : Spec ↧A ⟶ X h m, z ≫ inclusion h m = x) ↔ equations J m ↧A x = ⊥ :=
  (closed h m).choose_spec.choose_spec.2 ↧A x

/-- The incidence projection to the affine base. -/
def projection : X h m ⟶ Spec ↧R := inclusion h m ≫ prod.fst

/-- Retain the plane of a point of the incidence. -/
def plane (x : Spec ↧A ⟶ X h m) : Plane A (Fin n) (Fin 0) m :=
  grassPoints (Fin n) (Fin 0) m ↧A (x ≫ inclusion h m ≫ prod.snd)

theorem plane_map (g : A →+* B) (x : Spec ↧A ⟶ X h m) :
    plane h m (Spec.map (CommRingCat.ofHom g) ≫ x) = mapPlane g (plane h m x) := by
  unfold plane
  rw [Category.assoc]
  exact grassPoints_natural (CommRingCat.ofHom g) _

/-- A lift with prescribed affine base point. -/
abbrev Lifts (ψ : R →+* A) :=
  {x : Spec ↧A ⟶ X h m // x ≫ projection h m = Spec.map (CommRingCat.ofHom ψ)}

/-- The scheme equations vanish on the entire plane of a lift. -/
theorem plane_cut (ψ : R →+* A) (x : Lifts h m ψ) :
    J A ψ (rawPlane (plane h m x.val)) = ⊥ := by
  have hz := (lift_iff h m (x.val ≫ inclusion h m)).mp ⟨x.val, rfl⟩
  unfold equations at hz
  rw [Category.assoc, Category.assoc, ← projection, x.property, Spec.preimage_map] at hz
  exact hz

/-- The base point and plane determine the lift uniquely. -/
theorem plane_injective (ψ : R →+* A) :
    Function.Injective (fun x : Lifts h m ψ => plane h m x.val) := by
  intro x y he
  apply Subtype.ext
  apply (cancel_mono (inclusion h m)).mp
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc]
    exact x.property.trans y.property.symm
  · rw [Category.assoc, Category.assoc]
    exact (grassPoints (Fin n) (Fin 0) m ↧A).injective he

/-- Every plane satisfying the ideal rule gives a scheme lift. -/
theorem plane_surjective (ψ : R →+* A) (P : Plane A (Fin n) (Fin 0) m)
    (hp : J A ψ (rawPlane P) = ⊥) :
    ∃ x : Lifts h m ψ, plane h m x.val = P := by
  let q := (grassPoints (Fin n) (Fin 0) m ↧A).symm P
  let p : Spec ↧A ⟶ Ambient R n m := prod.lift (Spec.map (CommRingCat.ofHom ψ)) q
  have fst : p ≫ prod.fst = Spec.map (CommRingCat.ofHom ψ) := prod.lift_fst _ _
  have snd : grassPoints (Fin n) (Fin 0) m ↧A (p ≫ prod.snd) = P :=
    (congrArg (grassPoints (Fin n) (Fin 0) m ↧A) (prod.lift_snd _ _)).trans
      (Equiv.apply_symm_apply _ _)
  have hz : equations J m ↧A p = ⊥ := by
    unfold equations
    rw [fst, Spec.preimage_map, snd]
    exact hp
  obtain ⟨x,hx⟩ := (lift_iff h m p).mpr hz
  refine ⟨⟨x, ?_⟩, ?_⟩
  · change x ≫ inclusion h m ≫ prod.fst = Spec.map (CommRingCat.ofHom ψ)
    rw [← Category.assoc, hx, fst]
  · change plane h m x = P
    unfold plane
    rw [← Category.assoc, hx, snd]

/-- The unmarked incidence, tested on an arbitrary commutative algebra. -/
def points (ψ : R →+* A) :
    Lifts h m ψ ≃ {P : Plane A (Fin n) (Fin 0) m // J A ψ (rawPlane P) = ⊥} := by
  refine Equiv.ofBijective (fun x => ⟨plane h m x.val, plane_cut h m ψ x⟩) ⟨?_, ?_⟩
  · exact fun _ _ he => plane_injective h m ψ (congrArg Subtype.val he)
  · rintro ⟨P,hp⟩
    obtain ⟨x,hx⟩ := plane_surjective h m ψ P hp
    exact ⟨x, Subtype.ext hx⟩

theorem points_apply (ψ : R →+* A) (x : Lifts h m ψ) :
    (points h m ψ x).val = plane h m x.val := rfl

/-- Pullback of a lift along an arbitrary map of coefficient rings. -/
def mapLift (g : A →+* B) (ψ : R →+* A) (x : Lifts h m ψ) : Lifts h m (g.comp ψ) :=
  ⟨Spec.map (CommRingCat.ofHom g) ≫ x.val, by
    rw [Category.assoc, x.property, CommRingCat.ofHom_comp, Spec.map_comp]⟩

theorem points_natural (g : A →+* B) (ψ : R →+* A) (x : Lifts h m ψ) :
    (points h m (g.comp ψ) (mapLift h m g ψ x)).val = mapPlane g (points h m ψ x).val :=
  plane_map h m g x.val

theorem points_raw_natural (g : A →+* B) (ψ : R →+* A) (x : Lifts h m ψ) :
    rawPlane (points h m (g.comp ψ) (mapLift h m g ψ x)).val =
      Submodule.span B ((fun v : Fin n → A ↦ g ∘ v) ''
        (rawPlane (points h m ψ x).val : Set (Fin n → A))) := by
  rw [points_natural, rawPlane_map]

end ThreePlane.Closed
