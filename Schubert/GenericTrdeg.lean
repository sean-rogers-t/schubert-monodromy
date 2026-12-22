module

public import Schubert.DenseRational
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

/-!
# Generic quasi-finiteness and transcendence degree

A morphism dominant between integral schemes and quasi-finite at the
generic point induces a finite extension of the generic stalk fields.
The transcendence degree is thereby preserved over any ground field.
-/

noncomputable section
namespace Schubert.RedClosure
open CategoryTheory AlgebraicGeometry

universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ Spec ↧k) (f : X ⟶ Y) [IsDominant f]

theorem generic_image : f (genericPoint X) = genericPoint Y := by
  have hi := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ,f.denseRange.closure_eq] at hi
  exact hi.eq (genericPoint_spec Y)

theorem generic_hom (hf : f.QuasiFiniteAt (genericPoint X)) :
    ∃ i : Y.functionField ⟶ X.functionField, i.hom.QuasiFinite ∧
      Spec.map i ≫ Y.fromSpecStalk (genericPoint Y) = X.fromSpecStalk (genericPoint X) ≫ f := by
  unfold Scheme.functionField
  rw [← generic_image f]
  exact ⟨f.stalkMap _,hf,Scheme.SpecMap_stalkMap_fromSpecStalk _⟩

theorem generic_finite_field (hf : f.QuasiFiniteAt (genericPoint X)) :
    letI := functionAlgebra p
    letI := functionAlgebra (f ≫ p)
    ∃ i : Y.functionField →ₐ[k] X.functionField, i.toRingHom.Finite := by
  let := functionAlgebra p
  let := functionAlgebra (f ≫ p)
  obtain ⟨i,q,h⟩ := generic_hom f hf
  let : Algebra Y.functionField X.functionField := i.hom.toAlgebra
  let : Algebra.QuasiFinite Y.functionField X.functionField := q
  have e : Spec.preimage (Y.fromSpecStalk _ ≫ p) ≫ i =
      Spec.preimage (X.fromSpecStalk _ ≫ f ≫ p) := by
    rw [← Spec.map_inj,Spec.map_comp,Spec.map_preimage,Spec.map_preimage,
      ← Category.assoc,h,Category.assoc]
  exact ⟨{ toRingHom := i.hom
           commutes' := fun c => congrArg (fun φ => φ.hom c) e },Module.Finite.of_quasiFinite⟩

theorem trdeg_of_quasiFinite (hf : f.QuasiFiniteAt (genericPoint X)) :
    letI := functionAlgebra p
    letI := functionAlgebra (f ≫ p)
    Algebra.trdeg k X.functionField = Algebra.trdeg k Y.functionField := by
  let := functionAlgebra p
  let := functionAlgebra (f ≫ p)
  obtain ⟨i,hi⟩ := generic_finite_field p f hf
  let : Algebra Y.functionField X.functionField := i.toRingHom.toAlgebra
  let : Module.Finite Y.functionField X.functionField := hi
  let : IsScalarTower k Y.functionField X.functionField :=
    .of_algebraMap_eq fun c => (i.commutes c).symm
  have h : Algebra.trdeg Y.functionField X.functionField = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq k Y.functionField,h,add_zero]

theorem trdeg_of_equiv {E : Type u} [Field E] [Algebra k E] {I : Type u} [Finite I]
    (i : FractionRing (MvPolynomial I k) ≃ₐ[k] E) :
    Algebra.trdeg k E = (Nat.card I : Cardinal.{u}) := by
  let := Fintype.ofFinite I
  let A := MvPolynomial I k
  let := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  have h : Algebra.trdeg A (FractionRing A) = 0 := trdeg_eq_zero
  rw [← i.trdeg_eq,← trdeg_add_eq k A,h,add_zero,MvPolynomial.trdeg_of_isDomain,
    Cardinal.lift_id,Cardinal.mk_fintype,Nat.card_eq_fintype_card]

end Schubert.RedClosure
