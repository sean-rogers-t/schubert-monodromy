module

public import ThreeGlobal.ExchangeLRChart
public import ThreeGlobal.ExchangeLRFlagsSquare
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Complex approximation by independent input arrays

Choose a direction algebraically independent over the field of the
given entries. Every nonzero rational step along it gives an independent
array. Taking successively smaller steps gives density.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Chart

open Filter ThreePlane.Cover ThreePlane.Exchange
open scoped Topology

private theorem affine_free {I K L : Type} [Finite I] [Field K] [Field L] [Algebra K L]
    {y : I → L} (hy : AlgebraicIndependent K y) (x : I → K) (c : K) (hc : c ≠ 0) :
    AlgebraicIndependent K (fun i => algebraMap K L (x i) + algebraMap K L c * y i) := by
  let z := fun i => algebraMap K L (x i) + algebraMap K L c * y i
  have eq : IntermediateField.adjoin K (Set.range z) =
      IntermediateField.adjoin K (Set.range y) := by
    apply le_antisymm
    · let E := IntermediateField.adjoin K (Set.range y)
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      exact E.add_mem (E.algebraMap_mem _) (E.mul_mem (E.algebraMap_mem _)
        (IntermediateField.subset_adjoin K _ (Set.mem_range_self i)))
    let E := IntermediateField.adjoin K (Set.range z)
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have hz : z i ∈ E := IntermediateField.subset_adjoin K _ (Set.mem_range_self i)
    have ne : algebraMap K L c ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc
    have h := E.mul_mem (E.inv_mem (E.algebraMap_mem c)) (E.sub_mem hz (E.algebraMap_mem (x i)))
    change y i ∈ E
    simpa only [z,add_sub_cancel_left,inv_mul_cancel_left₀ ne] using h
  apply entries_independent_of_full_trdeg (x := z)
  rw [eq]
  exact entries_trdeg_lower_bound (x := y) id hy

variable {ι : Type} [Finite ι] {n q : ℕ} {d : ι → ℕ}

/-- Every complex input is a limit of free inputs for the same array shape. -/
theorem free_dense : Dense {x : Data n q d | Free x} := by
  let : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.mp (by
    rw [Cardinal.mk_complex]
    exact Cardinal.cantor _)
  intro x
  let f := fun i : Index q d × Fin n => x i.1 i.2
  let F := IntermediateField.adjoin ℚ (Set.range f)
  obtain ⟨y,hy⟩ := Obstruction.fresh_over (Index q d × Fin n)
    (infinite_trdeg (K := ℚ) (L := ℂ)) f
  let z : ℕ → Data n q d := fun k i j => x i j + (1/2 : ℂ)^k * y (i,j)
  have ht : Tendsto z atTop (𝓝 x) := by
    have h : Tendsto (fun k : ℕ => (1/2 : ℂ)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [zero_mul,add_zero] using (h.mul_const (y (i,j))).const_add (x i j)
  apply mem_closure_of_tendsto ht
  apply Eventually.of_forall
  intro k
  have a := affine_free hy (fieldEntries ℚ f) ((1/2 : F)^k)
    (pow_ne_zero _ (div_ne_zero one_ne_zero two_ne_zero))
  rw [show (fun i => algebraMap F ℂ (fieldEntries ℚ f i) + algebraMap F ℂ ((1/2 : F)^k) * y i) =
      (fun i : Index q d × Fin n => z k i.1 i.2) from by
    funext i
    rw [map_pow,map_div₀,map_one,map_ofNat]
    rfl] at a
  exact a.restrictScalars (algebraMap ℚ F).injective

end ThreePlane.Compute.LR.Chart
