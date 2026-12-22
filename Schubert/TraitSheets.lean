module

public import Schubert.TraitChart
public import Schubert.SheetsSymmetric

@[expose] public section

/-!
# Identifying the affine trait algebra with a whole geometric fiber

The affine square uses the whole pullback. Thus every lift corresponds
to a homomorphism of algebras, and postcomposition on homomorphisms is
exactly base change on the marked solutions.
-/

noncomputable section
namespace Schubert.Trait
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
variable {R S E : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [Field E] [Algebra R E]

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
def lifts : (S →ₐ[R] E) ≃ {w : Spec ↧E ⟶ X // w ≫ f = x} := by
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

open Global Descent

variable {α β ι : Type u} [Fintype α] [Fintype β] {c : ι → ℕ}
  {D : Model α β c} {j : Spec ↧S ⟶ D.X} {b : Spec ↧R ⟶ D.Y}
  (pb : IsPullback j (Spec.map (CommRingCat.ofHom (algebraMap R S))) D.proj b)
  {x : Spec ↧E ⟶ D.Y} (over : Spec.map (CommRingCat.ofHom (algebraMap R E)) ≫ b = x)
  {B : Inputs E α β c} (target : D.target ↧E x = B)

include pb over target in
def markedEquiv : (S →ₐ[R] E) ≃ Fiber B :=
  ((lifts pb over).trans (D.liftsEquiv x)).trans (Equiv.cast (congrArg Fiber target))

theorem marked_plane (φ : S →ₐ[R] E) :
    (markedEquiv pb over target φ).1 =
      (D.source ↧E (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j)).2.1 := by
  subst B
  exact congrArg (fun p => p.2.1) (D.liftsEquiv_source x (lifts pb over φ)).symm

theorem marked_action (σ : E →ₐ[R] E) (φ : S →ₐ[R] E) :
    (markedEquiv pb over target (σ.comp φ)).1 =
      mapPlane σ.toRingHom (markedEquiv pb over target φ).1 := by
  rw [marked_plane,marked_plane]
  change (D.source ↧E (Spec.map (CommRingCat.ofHom (σ.toRingHom.comp φ.toRingHom)) ≫ j)).2.1 = _
  rw [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc,D.source_nat]
  rfl

end Schubert.Trait
