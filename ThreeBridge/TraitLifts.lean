module

public import ThreeBridge.Trait

/-!
# Affine tests on a finite cover over a base stalk

The pullback equivalence of Schubert.TraitSheets is adapted to arbitrary
commutative test algebras. Postcomposition on algebra homomorphisms acts
by precomposition with Spec.map on lifts. This includes maps to nonreduced
test rings as well as automorphisms of the geometric generic field.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
variable {R S E : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing E] [Algebra R E]

theorem spec_over (φ : S →ₐ[R] E) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      Spec.map (CommRingCat.ofHom (algebraMap R E)) := by
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  congr 2
  exact φ.comp_algebraMap

section Lifts
variable {X Y : Scheme.{u}} {j : Spec ↧S ⟶ X} {f : X ⟶ Y} {b : Spec ↧R ⟶ Y}
  (pb : IsPullback j (Spec.map (CommRingCat.ofHom (algebraMap R S))) f b)
  {x : Spec ↧E ⟶ Y} (over : Spec.map (CommRingCat.ofHom (algebraMap R E)) ≫ b = x)

include pb over in
def liftsOfPullback : (S →ₐ[R] E) ≃ {w : Spec ↧E ⟶ X // w ≫ f = x} := by
  let g : (S →ₐ[R] E) → {w : Spec ↧E ⟶ X // w ≫ f = x} := fun φ =>
    ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j,by
      rw [Category.assoc,pb.w,← Category.assoc,spec_over,over]⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro φ ψ he
    have eq : Spec.map (CommRingCat.ofHom φ.toRingHom) =
        Spec.map (CommRingCat.ofHom ψ.toRingHom) :=
      pb.hom_ext (congrArg Subtype.val he) ((spec_over φ).trans (spec_over ψ).symm)
    exact AlgHom.ext fun t => congrArg (fun h => h.hom t) (Spec.map_inj.mp eq)
  · rintro ⟨w,hw⟩
    let t := pb.lift w (Spec.map (CommRingCat.ofHom (algebraMap R E))) (hw.trans over.symm)
    let φ := Spec.preimage t
    have hφ : CommRingCat.ofHom (algebraMap R S) ≫ φ =
        CommRingCat.ofHom (algebraMap R E) := by
      rw [← Spec.map_inj,Spec.map_comp,show Spec.map φ = t from Spec.map_preimage _]
      exact pb.lift_snd _ _ _
    let ψ : S →ₐ[R] E :=
      { toRingHom := φ.hom, commutes' := fun s => congrArg (fun h => h.hom s) hφ }
    refine ⟨ψ,Subtype.ext ?_⟩
    change Spec.map φ ≫ j = w
    rw [show Spec.map φ = t from Spec.map_preimage _]
    exact pb.lift_fst _ _ _

end Lifts

variable {X Y : Scheme.{u}} {f : X ⟶ Y} {b : Y}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra (Ring b) A] [Algebra (Ring b) B]

/-- Scheme lifts above the fixed map to the base through its stalk. -/
abbrev Lift (f : X ⟶ Y) (b : Y) (A : Type u) [CommRing A] [Algebra (Ring b) A] :=
  {w : Spec ↧A ⟶ X //
    w ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (Ring b) A)) ≫ Y.fromSpecStalk b}

/-- Change the test algebra, keeping the factorization through the same trait. -/
def Lift.map (g : A →ₐ[Ring b] B) (x : Lift f b A) : Lift f b B :=
  ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ x.val, by
    rw [Category.assoc, x.property, ← Category.assoc, spec_over]⟩

namespace Chart

variable {S : Type u} [CommRing S] [Algebra (Ring b) S] (C : Chart f b S)

/-- Every test over the base stalk sees the whole pullback. -/
def lifts (A : Type u) [CommRing A] [Algebra (Ring b) A] :
    (S →ₐ[Ring b] A) ≃ Lift f b A :=
  liftsOfPullback C.pb rfl

theorem lifts_apply (φ : S →ₐ[Ring b] A) :
    (C.lifts A φ).val = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ C.j := rfl

theorem lifts_natural (g : A →ₐ[Ring b] B) (φ : S →ₐ[Ring b] A) :
    (C.lifts B (g.comp φ)).val =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (C.lifts A φ).val := by
  change Spec.map (CommRingCat.ofHom (g.toRingHom.comp φ.toRingHom)) ≫ C.j = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, lifts_apply]

theorem lifts_comp (g : A →ₐ[Ring b] B) (φ : S →ₐ[Ring b] A) :
    C.lifts B (g.comp φ) = Lift.map g (C.lifts A φ) :=
  Subtype.ext (C.lifts_natural g φ)

end Chart
end ThreePlane.Trait
