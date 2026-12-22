module

public import Schubert.AffineYoneda
public import Mathlib.AlgebraicGeometry.Gluing

@[expose] public section

/-! # Affine charts and the change of chart

The functor is only specified on affine test schemes. A change of pivot
is the unique map which describes the same object in the new chart.
Testing on all rings keeps this true infinitesimally.
-/

noncomputable section
namespace Schubert.Atlas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Global

universe u

structure Data (I : Type u) where
  F : CommRingCat.{u} → Type u
  pull : ∀ {R S : CommRingCat.{u}}, (Spec S ⟶ Spec R) → F R → F S
  pull_id : ∀ {R} (p : F R), pull (𝟙 (Spec R)) p = p
  pull_comp : ∀ {R S T} (f : Spec S ⟶ Spec R) (g : Spec T ⟶ Spec S) (p : F R),
    pull (g ≫ f) p = pull g (pull f p)
  ring : I → CommRingCat.{u}
  read : ∀ (i : I) {R : CommRingCat.{u}}, (Spec R ⟶ Spec (ring i)) → F R
  inj : ∀ (i : I) {R : CommRingCat.{u}}, Function.Injective (read i (R := R))
  natural : ∀ (i : I) {R S : CommRingCat.{u}} (f : Spec S ⟶ Spec R)
    (a : Spec R ⟶ Spec (ring i)), read i (f ≫ a) = pull f (read i a)
  locus : ∀ (_i : I) {R : CommRingCat.{u}} (_p : F R), (Spec R).Opens
  locus_iff : ∀ (i : I) {R S : CommRingCat.{u}} (p : F R) (f : Spec S ⟶ Spec R),
    Set.range f ⊆ locus i p ↔ ∃ b : Spec S ⟶ Spec (ring i), read i b = pull f p
  cover : ∀ {R} (p : F R) (x : Spec R), ∃ i, x ∈ locus i p

namespace Data
variable {I : Type u} (A : Data I) {T T' : Scheme.{u}} {i j k : I}

abbrev X (i : I) := Spec (A.ring i)
def overlap (i j : I) : (A.X i).Opens := A.locus j (A.read i (𝟙 _))
abbrev inc (i j : I) := (A.overlap i j).ι

theorem in_overlap {R : CommRingCat.{u}} (a : Spec R ⟶ A.X i) (j : I) :
    Set.range a ⊆ A.overlap i j ↔ ∃ b : Spec R ⟶ A.X j, A.read j b = A.read i a := by
  rw [overlap,A.locus_iff, ← A.natural, Category.comp_id]

theorem overlap_self (i : I) : A.overlap i i = ⊤ := by
  have h := (A.in_overlap (𝟙 (A.X i)) i).mpr ⟨_,rfl⟩
  exact top_unique fun x _ => h ⟨x,rfl⟩

def Same (a : T ⟶ A.X i) (b : T ⟶ A.X j) : Prop :=
  ∀ (R : CommRingCat.{u}) (r : Spec R ⟶ T), A.read i (r ≫ a) = A.read j (r ≫ b)

theorem same_refl (a : T ⟶ A.X i) : A.Same a a := fun _ _ => rfl
theorem same_symm {a : T ⟶ A.X i} {b : T ⟶ A.X j} (h : A.Same a b) :
    A.Same b a := fun R r => (h R r).symm
theorem same_trans {a : T ⟶ A.X i} {b : T ⟶ A.X j} {d : T ⟶ A.X k}
    (h : A.Same a b) (h' : A.Same b d) : A.Same a d :=
  fun R r => (h R r).trans (h' R r)
theorem same_comp {a : T ⟶ A.X i} {b : T ⟶ A.X j} (h : A.Same a b) (g : T' ⟶ T) :
    A.Same (g ≫ a) (g ≫ b) := by
  intro R r
  rw [← Category.assoc,← Category.assoc]
  exact h R _
theorem same_eq {a b : T ⟶ A.X i} (h : A.Same a b) : a = b :=
  affine_ext _ _ fun R r => A.inj i (h R r)

theorem same_affine {R : CommRingCat.{u}} {a : Spec R ⟶ A.X i} {b : Spec R ⟶ A.X j} :
    A.Same a b ↔ A.read i a = A.read j b := by
  refine ⟨fun h => ?_,fun h S g => ?_⟩
  · simpa only [Category.id_comp] using h R (𝟙 _)
  · rw [A.natural,A.natural,h]

theorem same_range {a : T ⟶ A.X i} {b : T ⟶ A.X j} (h : A.Same a b) :
    Set.range a ⊆ A.overlap i j := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨l,y,rfl⟩ := T.affineCover.exists_eq x
  exact (A.in_overlap (T.affineCover.f l ≫ a) j).mpr
    ⟨_,(h _ (T.affineCover.f l)).symm⟩ ⟨y,rfl⟩

def factor {a : T ⟶ A.X i} {b : T ⟶ A.X j} (h : A.Same a b) :
    T ⟶ (A.overlap i j).toScheme :=
  IsOpenImmersion.lift (A.inc i j) a (by
    rw [inc, Scheme.Opens.range_ι]
    exact A.same_range h)

@[reassoc]
theorem factor_inc {a : T ⟶ A.X i} {b : T ⟶ A.X j} (h : A.Same a b) :
    A.factor h ≫ A.inc i j = a := IsOpenImmersion.lift_fac _ _ _

theorem exists_change (i j : I) :
    ∃! b : (A.overlap i j).toScheme ⟶ A.X j, A.Same (A.inc i j) b := by
  have h (R : CommRingCat.{u}) (x : Spec R ⟶ (A.overlap i j).toScheme) :
      ∃ b : Spec R ⟶ A.X j, A.read j b = A.read i (x ≫ A.inc i j) :=
    (A.in_overlap _ _).mp (by rintro _ ⟨r,rfl⟩; exact (x r).property)
  choose b hb using h
  have nat {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : Spec R ⟶ (A.overlap i j).toScheme) :
      b S (Spec.map φ ≫ x) = Spec.map φ ≫ b R x := by
    apply A.inj j
    rw [hb, Category.assoc, A.natural, A.natural, hb]
  obtain ⟨g,hg,_⟩ := affineYoneda b nat
  have e : A.Same (A.inc i j) g := by
    intro R r
    rw [hg,hb]
  exact ⟨g,e,fun g' h' => A.same_eq (A.same_trans (A.same_symm h') e)⟩

def changeChart (i j : I) := (A.exists_change i j).choose

theorem same_change (i j : I) : A.Same (A.inc i j) (A.changeChart i j) :=
  (A.exists_change i j).choose_spec.1

def transition (i j : I) := A.factor (A.same_symm (A.same_change i j))

@[reassoc]
theorem transition_inc (i j : I) :
    A.transition i j ≫ A.inc j i = A.changeChart i j := A.factor_inc _

end Data
end Schubert.Atlas
