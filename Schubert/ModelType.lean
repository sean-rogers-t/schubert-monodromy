module

public import Schubert.Represented
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

@[expose] public section

/-! # Local finite type via descent to finitely generated subrings

The universal point of each affine member of a source cover descends to
a smaller ring. The first factor of the resulting factorization is locally
of finite type because the composite is an open immersion. The second
factor has source of finite type over the integers. This argument does
not assume a finite presentation for either representing scheme.
-/

noncomputable section
namespace Schubert.Global
open CategoryTheory AlgebraicGeometry

universe u
variable {X Y : Scheme.{u}}

/-- Any morphism from an affine scheme of finite type over the integers
is locally of finite type. -/
theorem locallyOfFiniteType_from_affine {S : CommRingCat.{u}}
    (hS : Algebra.FiniteType ℤ S) (g : Spec S ⟶ Y) : LocallyOfFiniteType g := by
  have h : LocallyOfFiniteType (g ≫ Y.toSpecΓ) := by
    obtain ⟨φ,he⟩ := Spec.map_surjective (g ≫ Y.toSpecΓ)
    rw [← he]
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ Γ(Y, ⊤))
    rw [RingHom.ext_int (φ.hom.comp (algebraMap ℤ Γ(Y, ⊤))) (algebraMap ℤ S)]
    exact RingHom.finiteType_algebraMap.mpr hS
  exact locallyOfFiniteType_of_comp g Y.toSpecΓ

set_option backward.isDefEq.respectTransparency false in
/-- Factorization of affine opens suffices for any morphism from X. -/
theorem locallyOfFiniteType_of_affine_factors (f : X ⟶ Y)
    (fac : ∀ (R : CommRingCat.{u}) (x : Spec R ⟶ X), IsOpenImmersion x →
      ∃ (S : CommRingCat.{u}) (_ : Algebra.FiniteType ℤ S)
        (i : Spec R ⟶ Spec S) (q : Spec S ⟶ X), i ≫ q = x) :
    LocallyOfFiniteType f := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) (f:=f) X.affineCover]
  intro j
  obtain ⟨S,hS,i,q,eq⟩ := fac _ (X.affineCover.f j) inferInstance
  have hiq : LocallyOfFiniteType (i ≫ q) := by rw [eq]; infer_instance
  have hi := locallyOfFiniteType_of_comp i q
  have hq := locallyOfFiniteType_from_affine hS (q ≫ f)
  rw [← eq,Category.assoc]
  infer_instance

namespace Model
variable {α β ι : Type u} [Fintype α] [Fintype β] {c : ι → ℕ} (D : Model α β c)

/-- Descent of marked tuples suffices to establish local finite type. -/
theorem locallyOfFiniteType_of_descend
    (desc : ∀ (R : Type u) [CommRing R] (p : Total R α β c),
      ∃ S : Subring R, Algebra.FiniteType ℤ S ∧ ∃ q : Total S α β c, mapTotal S.subtype q = p) :
    LocallyOfFiniteType D.proj := by
  apply locallyOfFiniteType_of_affine_factors
  intro R x _
  obtain ⟨S,hS,q,eq⟩ := desc R (D.source R x)
  refine ⟨CommRingCat.of S, hS, Spec.map (CommRingCat.ofHom S.subtype),
    (D.source _).symm q, ?_⟩
  apply (D.source R).injective
  rw [D.source_nat,Equiv.apply_symm_apply]
  exact eq

end Model
end Schubert.Global
