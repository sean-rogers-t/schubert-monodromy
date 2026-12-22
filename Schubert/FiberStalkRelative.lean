module

public import Schubert.FiberStalkAlgebra
public import Schubert.DoubleMarked

@[expose] public section

/-!
# The stalk on the actual fiber over a field-valued input

Pasting pullback squares identifies the K-valued fiber of the k-scheme
with the rational fiber on the K-scheme. The comparison is with the
scheme-theoretic pullback, keeping its full local algebra.
-/

noncomputable section
namespace Schubert.FiberStalk
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Stalk Double

universe u
variable {X Y P X' Y' : Scheme.{u}} {K : Type u} [Field K]

abbrev liftPoint (f : X ⟶ Y) (x : Spec ↧K ⟶ X) : Spec ↧K ⟶ pullback f (x ≫ f) :=
  pullback.lift x (𝟙 _) (Category.id_comp _).symm

theorem paste_points (u : X ⟶ P) (v : X' ⟶ P) {Z : Scheme.{u}} (w : P ⟶ Z)
    (f : X ⟶ Y) (g : X' ⟶ Y') (h : Y ⟶ Z) (i : Y' ⟶ Z)
    (a : IsPullback u f w h) (b : IsPullback v g w i)
    (x : Spec ↧K ⟶ X) (y : Spec ↧K ⟶ X') (eq : x ≫ u = y ≫ v) :
    ∃ m : pullback f (x ≫ f) ⟶ X', IsPullback m (pullback.snd _ _) g (y ≫ g) ∧
      liftPoint f x ≫ m = y := by
  have rel : (x ≫ f) ≫ h = (y ≫ g) ≫ i := by
    rw [Category.assoc,Category.assoc,← a.toCommSq.w,← b.toCommSq.w,← Category.assoc,
      eq,Category.assoc]
  have c := (IsPullback.of_hasPullback f (x ≫ f)).paste_horiz a
  rw [rel] at c
  have t := IsPullback.of_right' c b
  refine ⟨_,t,?_⟩
  apply b.hom_ext
  · rw [Category.assoc,b.lift_fst,← Category.assoc]
    exact (congrArg (· ≫ u) (pullback.lift_fst _ _ _)).trans eq
  · rw [Category.assoc,b.lift_snd,← Category.assoc]
    rw [show liftPoint f x ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,Category.id_comp]

end Schubert.FiberStalk

namespace Schubert.Relative
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Global FrameMap Augmented
open Stalk Double FiberStalk DualNumber

universe u
variable (k : Type u) [Field k] {K α β ι : Type u} [Field K] [Algebra k K]
    [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    [DecidableEq ι] [DecidableEq β] [CharZero K]
    {e : (ι × β) ≃ Out α β ι a} {z : SFrame K α β a}

/-- Dual numbers on the actual scheme-theoretic fiber at the distinguished lift. -/
theorem dual_stalk_of_survives (h : Survives k e z)
    (dim : 0 < Fintype.card α + Fintype.card β)
    (t : Total K α β (Model.inputRanks α β a))
    (hx : t.2.1.toSubmodule = Intrinsic.graph z)
    (hy : underlying t.1 = Intrinsic.planes (FrameMap.forget z)) :
    let f := projection k α β a
    let x := marked k (a:=a) t
    let p := liftPoint f x
    letI := scalars p (pullback.snd f (x ≫ f))
    Nonempty (K[ε] ≃ₐ[K] ring p) := by
  let x := marked k (a:=a) t
  let y := marked K (a:=a) t
  let f := projection k α β a
  let g := projection K α β a
  let π := pullback.snd f (x ≫ f)
  let p := liftPoint f x
  let := scalars p π
  let := scalars y (g ≫ prod.fst)
  obtain ⟨m,sq,hy'⟩ := paste_points (toAbsolute k α β a) (toAbsolute K α β a)
    (problem α β a).proj f g (down k α β a) (down K α β a)
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) x y
    ((marked_absolute k (a:=a) t).trans (marked_absolute K (a:=a) t).symm)
  have yb : (y ≫ g) ≫ prod.fst = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((marked_field K (a:=a) t).trans (Spec.map_id _))
  obtain ⟨a₁⟩ := dual_fiber_of_survives h dim t hx hy
  obtain ⟨a₂⟩ := quotient_alg_iso y g sq p hy' (pullback.lift_snd _ _ _) prod.fst yb
  exact ⟨a₁.trans a₂⟩

end Schubert.Relative
