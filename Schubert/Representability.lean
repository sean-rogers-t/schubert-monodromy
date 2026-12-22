module

public import Schubert.RelativeGrass
public import Schubert.QuotientPoints
public import Mathlib.RingTheory.Finiteness.Cardinality

@[expose] public section

/-! # Representing Mathlib's Grassmannian functor for a finite module

The ambient module is assumed finitely generated. Relations need not
be finitely generated. The equivalence compares with the tensor-product
base change in Module.Grassmannian.functor on every commutative algebra.
-/

noncomputable section
namespace Schubert.Atlas
open CategoryTheory AlgebraicGeometry Module TensorProduct

universe u

variable {R M α β : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype α] [Fintype β] (f : ((α → R) × (β → R)) →ₗ[R] M)
  (hf : Function.Surjective f) (n : ℕ)

/-- A natural isomorphism, for the chosen generating family. -/
def presentationIso (hf : Function.Surjective f) :
    overPoints (Relations.model (LinearMap.ker f) n) ≅
      Grassmannian.functor.{u,u,u} (R := R) (M := M) n := by
  let L := LinearMap.ker f
  let e := fun (A : CommAlgCat.{u} R) =>
    (Relations.points L n A).trans (quotientPoints f hf n A).symm
  refine NatIso.ofComponents (fun A => (e A).toIso) ?_
  intro A B g
  apply ConcreteCategory.hom_ext
  intro x
  change e B ((overPoints (Relations.model L n)).map g x) =
    Grassmannian.map g.hom (e A x)
  apply (quotientPoints f hf n B).injective
  have cancel (C : CommAlgCat.{u} R) (y : (overPoints (Relations.model L n)).obj C) :
      quotientPoints f hf n C (e C y) = Relations.points L n C y :=
    Equiv.apply_symm_apply _ _
  apply Subtype.ext
  rw [quotientPoints_natural,cancel,cancel]
  exact Relations.natural L n g x

/-- A finite generating list in the universe of the test rings. -/
theorem presentation (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    ∃ (α β : Type u) (_ : Fintype α) (_ : Fintype β)
      (f : ((α → R) × (β → R)) →ₗ[R] M), Function.Surjective f := by
  obtain ⟨d,g,h⟩ := Module.Finite.exists_fin' R M
  let A := ULift.{u} (Fin d)
  let B := ULift.{u} (Fin 0)
  let projection : ((A → R) × (B → R)) →ₗ[R] (Fin d → R) :=
    { toFun := fun x i => x.1 ⟨i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨A,B,inferInstance,inferInstance,g.comp projection,?_⟩
  intro x
  obtain ⟨v,rfl⟩ := h x
  exact ⟨(fun i => v i.down,0),rfl⟩

/-- Representability on all affine tests over an arbitrary base ring.
The scheme is over Spec R and the functor on the right is Mathlib's. -/
theorem grassmannian_representable (R M : Type u) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (n : ℕ) :
    ∃ X : Over (Spec ↧R), Nonempty (overPoints X ≅
      Grassmannian.functor.{u,u,u} (R := R) (M := M) n) := by
  obtain ⟨α,β,_,_,f,hf⟩ := presentation R M
  exact ⟨Relations.model (LinearMap.ker f) n,⟨presentationIso f n hf⟩⟩

end Schubert.Atlas
