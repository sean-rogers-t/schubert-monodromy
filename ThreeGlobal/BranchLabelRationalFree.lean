module

public import ThreeGlobal.BranchLabelSpecial

/-!
# Descent of algebraic labels across free parameters

Over an arbitrary field, a rational expression in algebraically independent
parameters which is algebraic over the coefficient field is already a scalar.
Comparing polynomial coefficients after extending to the relative algebraic
closure avoids any specialization or assumption on field cardinality.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Residual

open Branch MvPolynomial

variable {K L E I J T : Type} [Field K] [Field E] [Field L] [Algebra K L] [Algebra E L]

theorem rational_of_free {x : J → L} (hx : AlgebraicIndependent E x)
    {z : L} (hz : z ∈ coordField E x) (ha : IsAlgebraic E z) :
    z ∈ Set.range (algebraMap E L) := by
  obtain ⟨u,hu,v,hv,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  rw [Algebra.adjoin_range_eq_range_aeval] at hu hv
  obtain ⟨p,rfl⟩ := (AlgHom.mem_range _).mp hu
  obtain ⟨q,rfl⟩ := (AlgHom.mem_range _).mp hv
  by_cases hq : q = 0
  · exact ⟨0,by rw [e,hq,map_zero,map_zero,div_zero]⟩
  let A := algebraicClosure E L
  let a : A := ⟨z,mem_algebraicClosure_iff.mpr ha⟩
  let f := algebraMap E A
  have poly : C a * map f q = map f p := by
    apply hx.algebraicClosure
    unfold f
    rw [map_mul,aeval_C,aeval_map_algebraMap,aeval_map_algebraMap]
    exact (eq_div_iff ((map_ne_zero_iff _ hx).mpr hq)).mp e
  obtain ⟨d,hd⟩ := exists_coeff_ne_zero hq
  have coef := congrArg (fun r : MvPolynomial J A => r.coeff d) poly
  rw [coeff_C_mul,coeff_map,coeff_map] at coef
  have eq : f (p.coeff d / q.coeff d) = a := by
    rw [map_div₀,div_eq_iff ((map_ne_zero_iff _ f.injective).mpr hd)]
    exact coef.symm
  exact ⟨_,congrArg Subtype.val eq⟩

variable {F : IntermediateField K L} {base : I → L} {x : T → L} {u : J → L} {z : L}

theorem algebraic_over_cut (hb : ∀ i, base i ∈ F)
    (ha : IsAlgebraic (coordField K base) z) : IsAlgebraic F z := by
  have le : Algebra.adjoin K (Set.range base) ≤ F.toSubalgebra := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact hb i
  exact Independent.algebraic_mono le (IntermediateField.isAlgebraic_adjoin_iff.mp ha)

/-- A label rational in the original coordinates descends to the field
of the marked cuts if the coordinates are rational in free lifts over that
field and the label is algebraic over the base. -/
theorem rational_label (hb : ∀ i, base i ∈ F) (hu : AlgebraicIndependent F u)
    (hx : ∀ i, x i ∈ coordField F u)
    (hz : z ∈ coordField K x) (ha : IsAlgebraic (coordField K base) z) :
    z ∈ F := by
  have le : coordField K x ≤ (coordField F u).restrictScalars K := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact hx i
  obtain ⟨c,hc⟩ := rational_of_free hu (le hz) (algebraic_over_cut hb ha)
  exact hc ▸ c.property

end ThreePlane.Exchange.Residual
