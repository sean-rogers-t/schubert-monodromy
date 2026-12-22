module

public import Schubert.ReducedIncidence
public import Schubert.InputFiniteType
public import Schubert.SmoothCriterion

@[expose] public section

/-! # Smoothness of the marked incidence scheme and the base over any field

For arbitrary local test rings, choose independent scalar parameters
by lifting frames. The resulting factorization through a polynomial
localization presents each stalk as a retract of a formally smooth
algebra. The projection from the marked source onto the input scheme
is a separate morphism, whose smoothness is not asserted here.
-/

namespace Schubert.Relative
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Global Smoothing

universe u
variable (k : Type u) [Field k] (α β : Type u) [Fintype α] [Fintype β]
    {ι : Type u} [Fintype ι] (a : ι → ℕ)

theorem base_structure_lfp : LocallyOfFinitePresentation (prod.fst : Base k α β a ⟶ Spec ↧k) := by
  have h : LocallyOfFiniteType (prod.fst : Base k α β a ⟶ Spec ↧k) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
      (IsPullback.of_hasBinaryProduct' (Spec ↧k) (problem α β a).Y).flip
      (problem α β a).target_finite_type
  infer_instance

/-- The whole product of input Grassmannians is smooth over the ground field. -/
theorem base_smooth : Smooth (prod.fst : Base k α β a ⟶ Spec ↧k) := by
  have := base_structure_lfp k α β a
  apply smooth_of_factors
  intro R _ _ f
  obtain ⟨_,B,rfl⟩ := input_test k f
  obtain ⟨A,_,_,_,_,_,φ,C,hC⟩ := Parametric.smooth_inputs_factor k B
  refine ⟨A,inferInstance,inferInstance,inferInstance,φ.toRingHom,input k (a := a) C,?_,?_⟩
  · rw [input_natural,hC]
  · rw [input,prod.lift_fst]

theorem marked_structure_lfp : LocallyOfFinitePresentation (toField k α β a) := by
  have := base_structure_lfp k α β a
  have h : LocallyOfFinitePresentation (projection k α β a) := by
    have := (problem α β a).finite_presentation
    exact inferInstanceAs
      (LocallyOfFinitePresentation (pullback.snd (problem α β a).proj (down k α β a)))
  unfold toField
  infer_instance

variable {α β a}

/-- The entire marked incidence is smooth over the ground field, including
the locus where some incidence spaces intersect in dimension greater than one. -/
theorem marked_smooth (hk : 0 < Fintype.card α) : Smooth (toField k α β a) := by
  have := marked_structure_lfp k α β a
  apply smooth_of_factors
  intro R _ _ f
  obtain ⟨_,T,rfl⟩ := marked_test k f
  obtain ⟨A,_,_,_,_,_,φ,C,hC⟩ := Parametric.smooth_marked_factor k hk T
  refine ⟨A,inferInstance,inferInstance,inferInstance,φ.toRingHom,marked k (a := a) C,?_,?_⟩
  · rw [marked_natural,hC]
  · rw [marked_field]

end Schubert.Relative
