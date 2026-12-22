module

public import Schubert.DenseFrameRank

@[expose] public section

/-! # Factorization by a basis of columns

A choice of pivot columns gives a factorization into an injection
and a matrix restricting to the identity on those columns.
-/

noncomputable section
namespace Schubert.Pair
open Matrix Module

variable {K α β : Type*} [Field K] [Fintype α] [Fintype β] [DecidableEq α]

/-- The columns indexed by `J` form a basis of the image of `D`,
and `U` gives the coordinates of every column in this basis. -/
structure Factor (D : Matrix β α K) (J : Finset α) (U : Matrix J α K) : Prop where
  inj : Function.Injective (D.submatrix id (Subtype.val : J → α)).mulVec
  pivot : ∀ j t : J, U j t.val = if j = t then 1 else 0
  eq : D = D.submatrix id (Subtype.val : J → α) * U

variable {D : Matrix β α K} {J : Finset α} {U : Matrix J α K}

omit [Fintype β] in
theorem factor_of_le
    (hinj : Function.Injective (D.submatrix id (Subtype.val : J → α)).mulVec)
    (hle : LinearMap.range D.mulVecLin ≤
      LinearMap.range (D.submatrix id (Subtype.val : J → α)).mulVecLin) :
    ∃ U : Matrix J α K, Factor D J U := by
  let P := D.submatrix id (Subtype.val : J → α)
  have col (j : α) : D.col j ∈ LinearMap.range P.mulVecLin := by
    apply hle
    exact ⟨Pi.single j 1,D.mulVec_single_one j⟩
  choose u hu using fun j => LinearMap.mem_range.mp (col j)
  change ∀ j, P *ᵥ u j = D.col j at hu
  refine ⟨Matrix.of fun r s => u s r,hinj,?_,?_⟩
  · intro j t
    have ht : u t.val = Pi.single t 1 := hinj ((hu t.val).trans (P.mulVec_single_one t).symm)
    simp [ht,Pi.single_apply]
  · ext r s
    exact congrFun (hu s).symm r

omit [Fintype β] in
theorem exists_factor (D : Matrix β α K) :
    ∃ J : Finset α, ∃ U : Matrix J α K, Factor D J U := by
  obtain ⟨b,_,_,hspan,hind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K D.col) (Set.empty_subset Set.univ)
  let J := (Set.toFinite b).toFinset
  have eq : (J : Set α) = b := Set.Finite.coe_toFinset _
  rw [← eq] at hind hspan
  rw [Set.image_univ,Set.image_eq_range] at hspan
  refine ⟨J,factor_of_le (Matrix.mulVec_injective_iff.mpr hind) ?_⟩
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  exact Submodule.span_le.mpr hspan

omit [Fintype β] [DecidableEq α] in
theorem pivot_range_le (D : Matrix β α K) (J : Finset α) :
    LinearMap.range (D.submatrix id (Subtype.val : J → α)).mulVecLin ≤
      LinearMap.range D.mulVecLin := by
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨j.val,rfl⟩

namespace Factor

omit [Fintype β] in
theorem range_eq (h : Factor D J U) :
    LinearMap.range D.mulVecLin =
      LinearMap.range (D.submatrix id (Subtype.val : J → α)).mulVecLin := by
  apply le_antisymm _ (pivot_range_le D J)
  conv_lhs => rw [h.eq,Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

omit [Fintype α] in
theorem card_le (h : Factor D J U) : J.card ≤ Fintype.card β := by
  simpa only [Module.finrank_pi,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective
      (f := (D.submatrix id (Subtype.val : J → α)).mulVecLin) h.inj

omit [Fintype β] in
theorem rank (h : Factor D J U) :
    finrank K (LinearMap.range D.mulVecLin) = J.card := by
  rw [h.range_eq,LinearMap.finrank_range_of_inj h.inj,Module.finrank_pi,Fintype.card_coe]

omit [Fintype β] in
theorem ker_dim (h : Factor D J U) :
    finrank K (LinearMap.ker D.mulVecLin) + J.card = Fintype.card α := by
  rw [add_comm,← h.rank,LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi]

end Factor
end Schubert.Pair
