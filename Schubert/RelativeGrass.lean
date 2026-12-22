module

public import Schubert.AtlasGrassmannian
public import Schubert.RelationIdeal
public import Schubert.ClosedRule

@[expose] public section

/-! # Grassmannians with relations

Start with a free ambient module over a base ring R, change the scheme
base to Spec R, and require the universal quotient to kill L. The
closed subscheme is defined by equations compatible with every change
of rings. No finite generation of L is used.
-/

noncomputable section
namespace Schubert.Atlas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Descent Global

universe u

/-- Affine tests over the base scheme. -/
def testSpec (R : Type u) [CommRing R] : (CommAlgCat.{u} R)ᵒᵖ ⥤ Over (Spec ↧R) :=
  (commAlgCatEquivUnder ↧R).op.functor ⋙ (Over.opEquivOpUnder (CommRingCat.of R)).inverse ⋙ Over.post Scheme.Spec

/-- The Yoneda functor of points restricted to the affine R-schemes. -/
abbrev overPoints {R : Type u} [CommRing R] (X : Over (Spec ↧R)) : CommAlgCat.{u} R ⥤ Type u :=
  (testSpec R).rightOp ⋙ yoneda.obj X

namespace Relations
variable {R α β : Type u} [CommRing R] [Fintype α] [Fintype β]
  (L : Submodule R ((α → R) × (β → R))) (n : ℕ)

abbrev ambient (R α β : Type u) [CommRing R] [Fintype α] [Fintype β] (n : ℕ) :=
  Spec ↧R ⨯ Grass α β n

def equations (A : CommRingCat.{u}) (x : Spec A ⟶ ambient R α β n) : Ideal A :=
  relationIdeal L (Spec.preimage (x ≫ prod.fst)).hom (grassPoints α β n A (x ≫ prod.snd))

theorem equations_map {A B : CommRingCat.{u}} (φ : A ⟶ B) (x : Spec A ⟶ ambient R α β n) :
    Ideal.map φ.hom (equations L n A x) = equations L n B (Spec.map φ ≫ x) := by
  rw [equations,equations,Category.assoc,Category.assoc,Spec.preimage_comp,
    Spec.preimage_map,grassPoints_natural]
  exact relationIdeal_map _ _ _ _

theorem exists_closed :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ ambient R α β n), IsClosedImmersion i ∧
      ∀ (A : CommRingCat.{u}) (x : Spec A ⟶ ambient R α β n),
        (∃ y : Spec A ⟶ Z, y ≫ i = x) ↔ equations L n A x = ⊥ :=
  closed_rule _ _ (equations_map L n)

def space := (exists_closed L n).choose
def incl : space L n ⟶ ambient R α β n := (exists_closed L n).choose_spec.choose
instance incl_closed : IsClosedImmersion (incl L n) :=
  (exists_closed L n).choose_spec.choose_spec.1

theorem lift_iff (A : CommRingCat.{u}) (x : Spec A ⟶ ambient R α β n) :
    (∃ y : Spec A ⟶ space L n, y ≫ incl L n = x) ↔ equations L n A x = ⊥ :=
  (exists_closed L n).choose_spec.choose_spec.2 A x

def model : Over (Spec ↧R) := Over.mk (incl L n ≫ prod.fst)

abbrev Point (A : CommAlgCat.{u} R) :=
  (testSpec R).obj (.op A) ⟶ model L n

abbrev Allowed (A : CommAlgCat.{u} R) :=
  {P : Plane A α β n // ∀ x, x ∈ L → mapAmbient (algebraMap R A) x ∈ P.toSubmodule}

variable {A B : CommAlgCat.{u} R}

def val (x : Point L n A) : Spec ↧A ⟶ space L n := x.left

theorem base (x : Point L n A) :
    val L n x ≫ incl L n ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
  Over.w x

def read (x : Point L n A) : Allowed L n A := by
  refine ⟨grassPoints α β n ↧A (val L n x ≫ incl L n ≫ prod.snd),?_⟩
  have eq := (lift_iff L n ↧A (val L n x ≫ incl L n)).mp ⟨_,rfl⟩
  rw [equations,Category.assoc,base,Spec.preimage_map,Category.assoc,relationIdeal_eq_bot] at eq
  exact eq

theorem injective (A : CommAlgCat.{u} R) : Function.Injective (read L n (A := A)) := by
  intro x y e
  have he : val L n x ≫ incl L n ≫ prod.snd = val L n y ≫ incl L n ≫ prod.snd :=
    (grassPoints α β n ↧A).injective (congrArg (fun v : Allowed L n A => v.val) e)
  have same : val L n x = val L n y := by
    apply (cancel_mono (incl L n)).mp
    apply prod.hom_ext
    · rw [Category.assoc,Category.assoc,base,base]
    · rw [Category.assoc,Category.assoc,he]
  exact Over.OverMorphism.ext same

theorem surjective (A : CommAlgCat.{u} R) : Function.Surjective (read L n (A := A)) := by
  rintro ⟨P,hP⟩
  let b := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let u := (grassPoints α β n ↧A).symm P
  let t := prod.lift b u
  obtain ⟨y,hy⟩ := (lift_iff L n ↧A t).mpr (by
    rw [equations,show t ≫ prod.fst = b from prod.lift_fst _ _,
      show t ≫ prod.snd = u from prod.lift_snd _ _,relationIdeal_eq_bot]
    simp only [b,u,Spec.preimage_map,Equiv.apply_symm_apply]
    exact hP)
  have e : y ≫ incl L n ≫ prod.fst = b := by
    rw [← Category.assoc,hy]
    exact prod.lift_fst _ _
  let x : Point L n A := Over.homMk y e
  refine ⟨x,Subtype.ext ?_⟩
  change grassPoints α β n ↧A (y ≫ incl L n ≫ prod.snd) = P
  rw [← Category.assoc,hy,show t ≫ prod.snd = u from prod.lift_snd _ _]
  exact Equiv.apply_symm_apply _ _

def points (A : CommAlgCat.{u} R) : (overPoints (model L n)).obj A ≃ Allowed L n A :=
  Equiv.ofBijective (read L n) ⟨injective L n A,surjective L n A⟩

theorem natural (g : A ⟶ B) (x : (overPoints (model L n)).obj A) :
    (points L n B ((overPoints (model L n)).map g x)).val =
    mapPlane g.hom.toRingHom (points L n A x).val := by
  let u := Spec.map (CommRingCat.ofHom g.hom.toRingHom)
  change grassPoints α β n ↧B ((u ≫ val L n x) ≫ incl L n ≫ prod.snd) =
    mapPlane g.hom.toRingHom (grassPoints α β n ↧A (val L n x ≫ incl L n ≫ prod.snd))
  rw [Category.assoc]
  exact grassPoints_natural (CommRingCat.ofHom g.hom.toRingHom) _

end Relations
end Schubert.Atlas
