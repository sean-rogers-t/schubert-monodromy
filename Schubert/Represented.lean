module

public import Schubert.GlobalProjection
public import Schubert.AffineYoneda

@[expose] public section

/-! # Scheme projection on a representing pair

A model supplies two representing schemes with their natural
identifications on all affine tests. Neither the projection nor its
finiteness properties are part of the data. The projection is obtained
by gluing and its fibers agree with the prescribed marked fibers on
every test algebra, including nonreduced rings.
-/

noncomputable section
namespace Schubert.Global
open CategoryTheory AlgebraicGeometry

universe u

/-- Representations of the two functors on all commutative rings. -/
structure Model (α β : Type u) [Fintype α] [Fintype β] {ι : Type u} (c : ι → ℕ) where
  X : Scheme.{u}
  Y : Scheme.{u}
  source : ∀ R : CommRingCat.{u}, (Spec R ⟶ X) ≃ Total R α β c
  target : ∀ R : CommRingCat.{u}, (Spec R ⟶ Y) ≃ Inputs R α β c
  source_nat : ∀ {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : Spec R ⟶ X),
    source S (Spec.map φ ≫ x) = mapTotal φ.hom (source R x)
  target_nat : ∀ {R S : CommRingCat.{u}} (φ : R ⟶ S) (y : Spec R ⟶ Y),
    target S (Spec.map φ ≫ y) = mapInputs φ.hom (target R y)

namespace Model
variable {α β ι : Type u} [Fintype α] [Fintype β] {c : ι → ℕ} (D : Model α β c)

/-- Uniqueness uses tests on all affine schemes. -/
theorem existsUnique_proj :
    ∃! f : D.X ⟶ D.Y, ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ D.X),
      D.target R (x ≫ f) = project (D.source R x) := by
  let t : ∀ R : CommRingCat.{u}, (Spec R ⟶ D.X) → (Spec R ⟶ D.Y) :=
    fun R x => (D.target R).symm (project (D.source R x))
  have nat {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : Spec R ⟶ D.X) :
      t S (Spec.map φ ≫ x) = Spec.map φ ≫ t R x := by
    apply (D.target S).injective
    simp only [t, D.source_nat, D.target_nat,project_map, Equiv.apply_symm_apply]
  obtain ⟨f,hf,uniq⟩ := affineYoneda t nat
  refine ⟨f,fun R x => ?_,fun g hg => uniq _ ?_⟩
  · rw [hf]
    exact (D.target R).apply_symm_apply _
  · intro R x
    exact (D.target R).eq_symm_apply.mpr (hg R x)

/-- The global scheme morphism forgetting the solution and its marks. -/
def proj : D.X ⟶ D.Y := D.existsUnique_proj.choose

@[simp] theorem proj_apply (R : CommRingCat.{u}) (x : Spec R ⟶ D.X) :
    D.target R (x ≫ D.proj) = project (D.source R x) :=
  D.existsUnique_proj.choose_spec.1 R x

theorem proj_unique (f : D.X ⟶ D.Y)
    (h : ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ D.X),
      D.target R (x ≫ f) = project (D.source R x)) : f = D.proj :=
  D.existsUnique_proj.unique h D.proj_apply

/-- Lifts to the global source are precisely marked solutions of the inputs. -/
def liftsEquiv {R : CommRingCat.{u}} (y : Spec R ⟶ D.Y) :
    {x : Spec R ⟶ D.X // x ≫ D.proj = y} ≃ Fiber (D.target R y) :=
  (Equiv.subtypeEquiv (D.source R) (fun x => by
    rw [← D.proj_apply, Equiv.apply_eq_iff_eq])).trans (fiberEquiv _).symm

theorem source_liftsEquiv_symm {R : CommRingCat.{u}} (y : Spec R ⟶ D.Y)
    (p : Fiber (D.target R y)) :
    D.source R ((D.liftsEquiv y).symm p).val = ⟨D.target R y,p⟩ :=
  (D.source R).apply_symm_apply _

theorem liftsEquiv_source {R : CommRingCat.{u}} (y : Spec R ⟶ D.Y)
    (x : {x : Spec R ⟶ D.X // x ≫ D.proj = y}) :
    D.source R x.val = ⟨D.target R y,D.liftsEquiv y x⟩ := by
  simpa only [Equiv.symm_apply_apply] using
    D.source_liftsEquiv_symm y (D.liftsEquiv y x)

end Model
end Schubert.Global
