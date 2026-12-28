module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! Adjoin a fresh scalar to a family of independent parameters. -/

@[expose] public section
namespace ThreePlane.Compute.Scalar

private theorem independent_option {T E L : Type} [Field E] [Field L] [Algebra E L]
    (x : T → E) (h : AlgebraicIndependent ℤ x) (t : L) (ht : Transcendental E t) :
    AlgebraicIndependent ℤ (fun i : Option T => i.elim t (algebraMap E L ∘ x)) := by
  let f := (algebraMap E L).toIntAlgHom
  have hx : AlgebraicIndependent ℤ (f ∘ x) := h.map (f := f) f.injective.injOn
  apply (hx.option_iff_transcendental t).mpr
  have le : Algebra.adjoin ℤ (Set.range (f ∘ x)) ≤ f.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨x i,rfl⟩
  apply Transcendental.of_tower_top_of_subalgebra_le le
  let e := AlgEquiv.ofInjective f f.injective
  refine Transcendental.of_ringHom_of_comp_eq e.symm (RingHom.id L) ht e.symm.injective ?_
  apply RingHom.ext
  intro z
  exact congrArg Subtype.val (e.apply_symm_apply z)

/-- The new scalar is transcendental over the entire old field.
The original parameters and the new scalar are jointly independent. -/
theorem with_parameter {T E : Type} [Field E] [CharZero E]
    (x : T → E) (h : AlgebraicIndependent ℤ x) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
      (_ : Algebra E L) (t : L), Transcendental E t ∧
      AlgebraicIndependent ℤ (fun i : Option T => i.elim t (algebraMap E L ∘ x)) := by
  let L := AlgebraicClosure (RatFunc E)
  let t := algebraMap (RatFunc E) L RatFunc.X
  have ht : Transcendental E t :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc E) L).injective).mpr
      RatFunc.transcendental_X
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,t,ht,
    independent_option x h t ht⟩

end ThreePlane.Compute.Scalar
