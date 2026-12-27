module

public import ThreeGlobal.ExchangeIntervalChain
public import ThreeGlobal.ExchangeGenericArithmetic

@[expose] public section
noncomputable section

namespace ThreePlane.Place

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Profile ThreePlane.Cover
open ThreePlane.Exchange ThreePlane.Exchange.Wreath ThreePlane.Duality Module
open ThreePlane.Exchange.Wreath.Intervals

variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    {k n m : ℕ} {a : ι → Fin k → ℕ} (s : Shape a n m)
    (P : ↥(solutions (geometricCell K ι n) a m))

/-- Generated over the actual flag field by the normalized column
coordinates in the coordinate charts. A coordinate with no unique normalized lift is set to zero. -/
def solutionField : IntermediateField (CellField K ι n) (Generic K ι n) :=
  IntermediateField.adjoin _ (Set.range fun u : Finset (Fin n) × Fin n × Fin n =>
    pivotColumn P.val u.1 u.2.1 u.2.2)

omit [Fintype ι] in
theorem solutionField_eq : solutionField P = fieldOf (geometricAction K n m a) P := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨⟨w,i,j⟩,rfl⟩
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro g hg
    have fix : conjugatePlane g P.val = P.val := congrArg Subtype.val (mem_point.mp hg)
    exact (pivotColumn_conjugate g P.val w i j).symm.trans
      (congrArg (fun Q => pivotColumn Q w i j) fix)
  conv => rhs; rw [← InfiniteGalois.fixedField_fixingSubgroup (solutionField P)]
  apply IntermediateField.fixedField_le
  intro g hg
  rw [mem_point]
  apply Subtype.ext
  apply eq_of_pivotColumn_eq
  intro w i j
  change pivotColumn (conjugatePlane g P.val) _ _ _ = _
  rw [pivotColumn_conjugate]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _
    (IntermediateField.subset_adjoin _ _ ⟨(w,i,j),rfl⟩)

omit [Fintype ι] [CharZero K] in
theorem point_open :
    IsOpen (Intervals.point (geometricAction K n m a) P :
      Set (Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n)) := by
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  have fix : ∀ᶠ σ : Generic K ι n ≃ₐ[CellField K ι n] Generic K ι n in nhds 1,
      ∀ w i j, σ (pivotColumn P.val w i j) = pivotColumn P.val w i j := by
    refine Filter.eventually_all.mpr fun w => Filter.eventually_all.mpr fun i =>
      Filter.eventually_all.mpr fun j => ?_
    exact (stabilizer_isOpen_of_isIntegral (K := CellField K ι n)
      (pivotColumn P.val w i j)).mem_nhds (Subgroup.one_mem _)
  filter_upwards [fix] with σ h
  apply mem_point.mpr
  apply Subtype.ext
  apply eq_of_pivotColumn_eq
  intro w i j
  exact (pivotColumn_conjugate σ P.val w i j).trans (h w i j)

include s in
theorem solutionField_degree : finrank (CellField K ι n) (solutionField P) =
    genericDegree K n m a := by
  obtain ⟨g,_⟩ := arithmetic_full s (Nat.card_pos_iff.mpr
    ⟨⟨P⟩,(geometric_cell_finite K s).1⟩)
  rw [solutionField_eq]
  exact field_degree g.transitive (point_open P)

end ThreePlane.Place
