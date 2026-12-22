module

public import Schubert.AtlasOverlap

@[expose] public section

/-! # Finite principal refinements

One interface for gluing a scheme morphism and gluing an affine family.
All compatibilities are tested on arbitrary affine maps into a pair of
patches agreeing in the base.
-/

noncomputable section
namespace Schubert.Atlas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Global

universe u
structure Patch (R : CommRingCat.{u}) where
  J : Type u
  fin : Finite J
  s : J → R
  span : Ideal.span (Set.range s) = ⊤

attribute [instance] Patch.fin

namespace Patch
variable {R : CommRingCat.{u}} (C : Patch R)
abbrev ring (i : C.J) : CommRingCat.{u} := ↧(Localization.Away (C.s i))
abbrev leg (i : C.J) : Spec (C.ring i) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (C.s i))))

abbrev cover := (Scheme.affineOpenCoverOfSpanRangeEqTop C.s C.span).openCover

theorem hom_ext {Y : Scheme.{u}} {a b : Spec R ⟶ Y}
    (h : ∀ i : C.J, C.leg i ≫ a = C.leg i ≫ b) : a = b :=
  C.cover.hom_ext _ _ h

theorem exists_hom {Y : Scheme.{u}} (a : ∀ i, Spec (C.ring i) ⟶ Y)
    (ha : ∀ (i j : C.J) (S : CommRingCat.{u}) (f : Spec S ⟶ Spec (C.ring i))
      (g : Spec S ⟶ Spec (C.ring j)), f ≫ C.leg i = g ≫ C.leg j → f ≫ a i = g ≫ a j) :
    ∃ x : Spec R ⟶ Y, ∀ i, C.leg i ≫ x = a i := by
  have agree (i j : C.J) :
      pullback.fst (C.leg i) (C.leg j) ≫ a i = pullback.snd (C.leg i) (C.leg j) ≫ a j := by
    apply affine_ext
    intro S p
    rw [← Category.assoc,← Category.assoc p (pullback.snd _ _) _]
    apply ha
    rw [Category.assoc,pullback.condition,Category.assoc]
  exact ⟨C.cover.glueMorphisms a agree,C.cover.ι_glueMorphisms a agree⟩

theorem refine_opens {I : Type u} (U : I → (Spec R).Opens)
    (cover : ∀ x : Spec R, ∃ i, x ∈ U i) :
    ∃ D : Patch R, ∀ j : D.J, ∃ i : I, Set.range (D.leg j) ⊆ U i := by
  classical
  have small (x : PrimeSpectrum R) : ∃ r : R, x ∈ PrimeSpectrum.basicOpen r ∧
      ∃ i : I, (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ⊆ ((U i : Set (Spec R)) : Set (PrimeSpectrum R)) := by
    obtain ⟨i,hx⟩ := cover x
    obtain ⟨_,⟨r,rfl⟩,hr,h⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).isOpen_iff.mp
      (U i).isOpen x hx
    exact ⟨r,hr,i,h⟩
  choose r h using small
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (PrimeSpectrum.basicOpen (r x) : Set (PrimeSpectrum R)))
    (fun _ => (PrimeSpectrum.basicOpen _).isOpen)
    (fun x _ => Set.mem_iUnion_of_mem x (h x).1)
  let s : t → R := fun j => r j
  have sp : Ideal.span (Set.range s) = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp
    apply top_unique
    intro x _
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
    obtain ⟨hj',hx⟩ := Set.mem_iUnion.mp hj
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨j,hj'⟩,hx⟩
  refine ⟨⟨t,inferInstance,s,sp⟩,fun j => ?_⟩
  obtain ⟨i,hi⟩ := (h j.val).2
  refine ⟨i,?_⟩
  change Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (s j)))) ⊆ _
  rw [PrimeSpectrum.localization_away_comap_range _ (s j)]
  exact hi

end Patch

namespace Data
variable {I : Type u} (A : Data I)

/-- The sheaf condition needed here, expressed entirely on commutative rings. -/
def DescentProperty : Prop :=
  ∀ {R : CommRingCat.{u}} (D : Patch R) (p : ∀ j, A.F (D.ring j)),
    (∀ (i j : D.J) (S : CommRingCat.{u}) (f : Spec S ⟶ Spec (D.ring i))
      (g : Spec S ⟶ Spec (D.ring j)), f ≫ D.leg i = g ≫ D.leg j →
        A.pull f (p i) = A.pull g (p j)) →
      ∃! q : A.F R, ∀ i, A.pull (D.leg i) q = p i

theorem ext_patch (h : A.DescentProperty) {R : CommRingCat.{u}} (D : Patch R)
    {p q : A.F R} (e : ∀ i, A.pull (D.leg i) p = A.pull (D.leg i) q) : p = q := by
  apply (h D (fun i => A.pull (D.leg i) q) ?_).unique e (fun _ => rfl)
  intro i j S f g he
  rw [← A.pull_comp,he,A.pull_comp]

end Data
end Schubert.Atlas
