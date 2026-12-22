module

public import Schubert.AtlasCover
public import Schubert.AtlasGluing

@[expose] public section

/-! # The functor of points of a glued atlas

Affine points of the glued scheme need only factor through the charts
locally. Descent along a finite principal refinement suffices. Both
directions below are independent of the chosen refinement.
-/

noncomputable section
namespace Schubert.Atlas.Data
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
variable {I : Type u} (A : Data I) {R S : CommRingCat.{u}}

instance chart_open_immersion (i : I) : IsOpenImmersion (A.chart i) :=
  Scheme.GlueData.ι_isOpenImmersion A.glue i

/-- Every scheme point can be read in charts on a finite principal cover. -/
theorem chart_patch (x : Spec R ⟶ A.scheme) :
    ∃ D : Patch R, ∀ i : D.J, ∃ (j : I) (a : Spec (D.ring i) ⟶ A.X j),
      a ≫ A.chart j = D.leg i ≫ x := by
  let U : I → (Spec R).Opens := fun i => x ⁻¹ᵁ (A.chart i).opensRange
  have cov (t : Spec R) : ∃ i, t ∈ U i := by
    obtain ⟨i,y,hy⟩ := A.glue.ι_jointly_surjective (x t)
    exact ⟨i,y,hy⟩
  obtain ⟨D,hD⟩ := Patch.refine_opens U cov
  refine ⟨D,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hD i
  have h : Set.range (D.leg i ≫ x) ⊆ Set.range (A.chart j) := by
    rintro _ ⟨z,rfl⟩
    exact hj ⟨z,rfl⟩
  exact ⟨j,IsOpenImmersion.lift _ _ h,IsOpenImmersion.lift_fac _ _ h⟩

/-- The affine family p describes x on every chart, after every base change. -/
def Matches (x : Spec R ⟶ A.scheme) (p : A.F R) : Prop :=
  ∀ (S : CommRingCat.{u}) (f : Spec S ⟶ Spec R) (i : I) (a : Spec S ⟶ A.X i),
    a ≫ A.chart i = f ≫ x → A.read i a = A.pull f p

theorem matches_comp {x : Spec R ⟶ A.scheme} {p : A.F R} (h : A.Matches x p)
    (f : Spec S ⟶ Spec R) : A.Matches (f ≫ x) (A.pull f p) := by
  intro T g i a ha
  rw [← A.pull_comp]
  exact h T (g ≫ f) i a (by rw [Category.assoc,ha])

theorem matches_chart {i : I} (a : Spec R ⟶ A.X i) :
    A.Matches (a ≫ A.chart i) (A.read i a) := by
  intro S f j b hb
  rw [← A.natural]
  exact (A.chart_eq_iff _ _).mp (by rw [Category.assoc,hb])

theorem matches_ext {x y : Spec R ⟶ A.scheme} {p : A.F R}
    (hx : A.Matches x p) (hy : A.Matches y p) : x = y := by
  obtain ⟨D,hD⟩ := A.chart_patch x
  apply D.hom_ext
  intro i
  obtain ⟨j,a,ha⟩ := hD i
  obtain ⟨C,hC⟩ := A.chart_patch (D.leg i ≫ y)
  apply C.hom_ext
  intro k
  obtain ⟨l,b,hb⟩ := hC k
  rw [← ha,← hb,← Category.assoc]
  apply (A.chart_eq_iff _ _).mpr
  rw [A.natural,hx _ _ _ _ ha,(A.matches_comp hy (D.leg i)) _ _ _ _ hb]

variable (h : A.DescentProperty)
include h

theorem matches_unique {x : Spec R ⟶ A.scheme} {p q : A.F R}
    (hp : A.Matches x p) (hq : A.Matches x q) : p = q := by
  obtain ⟨D,hD⟩ := A.chart_patch x
  apply A.ext_patch h D
  intro i
  obtain ⟨j,a,ha⟩ := hD i
  exact (hp _ _ j a ha).symm.trans (hq _ _ j a ha)

/-- Agreement on a principal cover persists after any change of rings. -/
theorem matches_of_patch (x : Spec R ⟶ A.scheme) (p : A.F R)
    (D : Patch R) (e : ∀ i, A.Matches (D.leg i ≫ x) (A.pull (D.leg i) p)) :
    A.Matches x p := by
  intro S f j a ha
  let U : D.J → (Spec S).Opens := fun i => f ⁻¹ᵁ (D.leg i).opensRange
  have cover (s : Spec S) : ∃ i, s ∈ U i := by
    obtain ⟨i,t,ht⟩ := D.cover.exists_eq (f s)
    exact ⟨i,t,ht⟩
  obtain ⟨C,hC⟩ := Patch.refine_opens U cover
  apply A.ext_patch h C
  intro k
  obtain ⟨i,hi⟩ := hC k
  have hh : Set.range (C.leg k ≫ f) ⊆ Set.range (D.leg i) := by
    rintro _ ⟨r,rfl⟩
    exact hi ⟨r,rfl⟩
  let g := IsOpenImmersion.lift _ _ hh
  have hg : g ≫ D.leg i = C.leg k ≫ f := IsOpenImmersion.lift_fac _ _ _
  rw [← A.natural, ← A.pull_comp, ← hg,A.pull_comp]
  apply e i
  rw [Category.assoc,ha,← Category.assoc g,hg,Category.assoc]

/-- Glue the family furnished by the charts of a morphism. -/
theorem exists_family (x : Spec R ⟶ A.scheme) : ∃! p, A.Matches x p := by
  obtain ⟨D,hD⟩ := A.chart_patch x
  choose j a ha using hD
  have comp (i k : D.J) (S : CommRingCat.{u}) (f : Spec S ⟶ Spec (D.ring i))
      (g : Spec S ⟶ Spec (D.ring k)) (he : f ≫ D.leg i = g ≫ D.leg k) :
      A.pull f (A.read _ (a i)) = A.pull g (A.read _ (a k)) := by
    rw [← A.natural,← A.natural,← A.chart_eq_iff]
    rw [Category.assoc,Category.assoc,ha,ha,← Category.assoc,he,Category.assoc]
  obtain ⟨p,hp,_⟩ := h D (fun i => A.read _ (a i)) comp
  have m : A.Matches x p := A.matches_of_patch h x p D fun i => by
    rw [← ha,hp]
    exact A.matches_chart _
  exact ⟨p,m,fun _ hn => A.matches_unique h hn m⟩

/-- Conversely, the local chart morphisms of an affine family glue. -/
theorem exists_morphism (p : A.F R) : ∃! x, A.Matches x p := by
  obtain ⟨D,hD⟩ := Patch.refine_opens (fun i => A.locus i p) (A.cover p)
  have loc (i : D.J) : ∃ (j : I) (a : Spec (D.ring i) ⟶ A.X j),
      A.read j a = A.pull (D.leg i) p := by
    obtain ⟨j,hj⟩ := hD i
    exact ⟨j,(A.locus_iff _ _ _).mp hj⟩
  choose j a ha using loc
  have comp (i k : D.J) (S : CommRingCat.{u}) (f : Spec S ⟶ Spec (D.ring i))
      (g : Spec S ⟶ Spec (D.ring k)) (he : f ≫ D.leg i = g ≫ D.leg k) :
      f ≫ a i ≫ A.chart (j i) = g ≫ a k ≫ A.chart (j k) := by
    rw [← Category.assoc,← Category.assoc, A.chart_eq_iff,A.natural,A.natural,
      ha,ha,← A.pull_comp,he,A.pull_comp]
  obtain ⟨x,hx⟩ := D.exists_hom (fun i => a i ≫ A.chart (j i)) comp
  have m : A.Matches x p := A.matches_of_patch h x p D fun i => by
    rw [hx,← ha]
    exact A.matches_chart _
  exact ⟨x,m,fun _ hn => A.matches_ext hn m⟩

variable (R) in
def points (h : A.DescentProperty) : (Spec R ⟶ A.scheme) ≃ A.F R where
  toFun x := (A.exists_family h x).choose
  invFun p := (A.exists_morphism h p).choose
  left_inv x := A.matches_ext (A.exists_morphism h _).choose_spec.1
    (A.exists_family h x).choose_spec.1
  right_inv p := A.matches_unique h (A.exists_family h _).choose_spec.1
    (A.exists_morphism h p).choose_spec.1

theorem points_natural (f : Spec S ⟶ Spec R) (x : Spec R ⟶ A.scheme) :
    A.pull f (A.points R h x) = A.points S h (f ≫ x) :=
  A.matches_unique h (A.matches_comp (A.exists_family h x).choose_spec.1 f)
    (A.exists_family h _).choose_spec.1

end Schubert.Atlas.Data
