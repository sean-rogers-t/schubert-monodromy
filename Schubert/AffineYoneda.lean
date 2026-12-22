module

public import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public section

/-! # Constructing a scheme morphism from its action on affine tests

Cover the source by affine opens. Agreement of the proposed morphisms
on an overlap can itself be tested on an affine cover of the overlap.
After gluing, the given action on an arbitrary test is recovered by
pulling the source cover back to the test.
-/

noncomputable section
namespace Schubert.Global
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Affine tests detect equality of morphisms, without an affineness
or separation hypothesis on the source or target. -/
theorem affine_ext (f g : X ⟶ Y)
    (h : ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ X), x ≫ f = x ≫ g) : f = g :=
  X.affineCover.hom_ext _ _ (fun i => h _ (X.affineCover.f i))

set_option backward.isDefEq.respectTransparency false in
/-- A natural operation on ring-valued points of schemes comes from
a unique morphism of schemes. -/
theorem affineYoneda
    (t : ∀ R : CommRingCat.{u}, (Spec R ⟶ X) → (Spec R ⟶ Y))
    (nat : ∀ {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : Spec R ⟶ X),
      t S (Spec.map φ ≫ x) = Spec.map φ ≫ t R x) :
    ∃! f : X ⟶ Y, ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ X), x ≫ f = t R x := by
  have natural {R S : CommRingCat.{u}} (p : Spec S ⟶ Spec R) (x : Spec R ⟶ X) :
      p ≫ t R x = t S (p ≫ x) := by
    obtain ⟨φ,rfl⟩ := Spec.map_surjective p
    exact (nat φ x).symm
  let U := X.affineCover
  let g : ∀ i, U.X i ⟶ Y := fun i => t _ (U.f i)
  have on_overlap : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ g i =
      pullback.snd (U.f i) (U.f j) ≫ g j := by
    intro i j
    apply affine_ext
    intro R p
    rw [← Category.assoc, ← Category.assoc p (pullback.snd _ _) _]
    exact (natural (p ≫ pullback.fst (U.f i) (U.f j)) (U.f i)).trans
      ((congrArg (t R) (by rw [Category.assoc, pullback.condition, Category.assoc])).trans
        (natural (p ≫ pullback.snd (U.f i) (U.f j)) (U.f j)).symm)
  let f := U.glueMorphisms g on_overlap
  have chart (i) : U.f i ≫ f = g i := U.ι_glueMorphisms g on_overlap i
  have eval (R : CommRingCat.{u}) (x : Spec R ⟶ X) : x ≫ f = t R x := by
    apply Scheme.Cover.hom_ext (U.pullback₁ x)
    intro i
    change pullback.fst x (U.f i) ≫ x ≫ f = pullback.fst x (U.f i) ≫ t R x
    rw [pullback.condition_assoc, chart]
    apply affine_ext
    intro S p
    rw [← Category.assoc, ← Category.assoc p (pullback.fst _ _) _]
    exact (natural (p ≫ pullback.snd x (U.f i)) (U.f i)).trans
      ((congrArg (t S) (by rw [Category.assoc, ← pullback.condition, Category.assoc])).trans
        (natural (p ≫ pullback.fst x (U.f i)) x).symm)
  exact ⟨f,eval,fun f' hf' => affine_ext _ _ fun R x => (hf' R x).trans (eval R x).symm⟩

end Schubert.Global
