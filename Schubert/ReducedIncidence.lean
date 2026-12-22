module

public import Schubert.ReducedCriterion
public import Schubert.ReducedParameters
public import Schubert.RelativeMarked

@[expose] public section

/-! # The marked incidence and its base are reduced

Use the affine functors even for the canonical morphism from each
local ring. No characteristic or enumerative assumption is needed.
-/

noncomputable section
namespace Schubert
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Global

universe u
variable {α β ι : Type u} [Fintype α] [Fintype β] {a c : ι → ℕ}

namespace Global.Model

theorem target_domain_factors (D : Model α β c) : HasDomainFactors D.Y := by
  intro R _ _ f
  obtain ⟨A,_,_,_,φ,C,hC⟩ := Parametric.inputs_factor ℤ (D.target _ f)
  refine ⟨A,inferInstance,inferInstance,φ.toRingHom,(D.target _).symm C,?_⟩
  apply (D.target _).injective
  rw [D.target_nat,Equiv.apply_symm_apply]
  exact hC

theorem source_domain_factors (D : Model α β (inputRanks α β a))
    (hk : 0 < Fintype.card α) : HasDomainFactors D.X := by
  intro R _ _ f
  obtain ⟨A,_,_,_,φ,C,hC⟩ := Parametric.marked_factor ℤ hk (D.source _ f)
  refine ⟨A,inferInstance,inferInstance,φ.toRingHom,(D.source _).symm C,?_⟩
  apply (D.source _).injective
  rw [D.source_nat,Equiv.apply_symm_apply]
  exact hC

theorem target_reduced (D : Model α β c) : AlgebraicGeometry.IsReduced D.Y :=
  D.target_domain_factors.reduced

theorem source_reduced (D : Model α β (inputRanks α β a))
    (hk : 0 < Fintype.card α) : AlgebraicGeometry.IsReduced D.X :=
  (source_domain_factors (a := a) D hk).reduced

end Global.Model

namespace Relative
variable (k : Type u) [Field k] [Fintype ι] {R : Type u} [CommRing R]

/-- The structural map of an arbitrary test makes it an algebra test. -/
theorem input_test (f : Spec ↧R ⟶ Base k α β a) :
    ∃ (_ : Algebra k R) (B : Inputs R α β (Model.inputRanks α β a)),
      input k (a := a) B = f := by
  let ψ := Spec.preimage (f ≫ prod.fst)
  let : Algebra k R := ψ.hom.toAlgebra
  refine ⟨inferInstance,(problem α β a).target _ (f ≫ down k α β a),?_⟩
  apply prod.hom_ext
  · rw [input,prod.lift_fst]
    exact Spec.map_preimage _
  · change _ ≫ down k α β a = _
    rw [input_down]
    exact Equiv.symm_apply_apply _ _

/-- The source functor also accounts for all affine tests after extension of scalars. -/
theorem marked_test (f : Spec ↧R ⟶ Marked k α β a) :
    ∃ (_ : Algebra k R) (T : Total R α β (Model.inputRanks α β a)),
      marked k (a := a) T = f := by
  let ψ := Spec.preimage (f ≫ toField k α β a)
  let : Algebra k R := ψ.hom.toAlgebra
  refine ⟨inferInstance,(problem α β a).source _ (f ≫ toAbsolute k α β a),?_⟩
  apply marked_ext
  · rw [marked_absolute]
    exact Equiv.symm_apply_apply _ _
  · rw [marked_field]
    exact Spec.map_preimage _

theorem base_domain_factors (α β : Type u) [Fintype α] [Fintype β] (a : ι → ℕ) :
    HasDomainFactors (Base k α β a) := by
  intro R _ _ f
  obtain ⟨_,B,rfl⟩ := input_test k f
  obtain ⟨A,_,_,_,φ,C,hC⟩ := Parametric.inputs_factor k B
  refine ⟨A,inferInstance,inferInstance,φ.toRingHom,input k (a := a) C,?_⟩
  rw [input_natural,hC]

theorem marked_domain_factors (hk : 0 < Fintype.card α) : HasDomainFactors (Marked k α β a) := by
  intro R _ _ f
  obtain ⟨_,T,rfl⟩ := marked_test k f
  obtain ⟨A,_,_,_,φ,C,hC⟩ := Parametric.marked_factor k hk T
  refine ⟨A,inferInstance,inferInstance,φ.toRingHom,marked k (a := a) C,?_⟩
  rw [marked_natural,hC]

/-- Geometric reducedness of the base, stated over any field. -/
theorem base_reduced (α β : Type u) [Fintype α] [Fintype β] (a : ι → ℕ) :
    AlgebraicGeometry.IsReduced (Base k α β a) := (base_domain_factors k α β a).reduced

/-- Geometric reducedness of the full marked scheme, including the nonfinite locus. -/
theorem marked_reduced (hk : 0 < Fintype.card α) :
    AlgebraicGeometry.IsReduced (Marked k α β a) := (marked_domain_factors k hk).reduced

end Relative
end Schubert
