module

public import ThreeGlobal.ExchangeLRDiagPivot
public import ThreeGlobal.ExchangeLRDiagGraph
public import ThreeGlobal.ExchangeLRSlice

/-!
# Echelon coordinates and the closed incidence conditions

The pivot rows of a chart recover the coefficients of a vector in
the plane. If the plane meets a flag step in dimension at least i+1,
the i-th ordered pivot of any nonsingular minor must lie in that step.
For upper echelon representatives the converse holds too.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Diag

open Matrix PairSystem Module

variable {n k : ℕ} {p : Fin k → Fin n} {F : Mat n n} {X : Mat n k}

private theorem prefix_zero (hf : IsUnit F.det) {v : Fin n → ℂ} {t : ℕ}
    (h : v ∈ Slice.prefix F t) {j : Fin n} (hj : t ≤ j.val) : (F⁻¹ *ᵥ v) j = 0 := by
  let f := (LinearMap.proj j).comp F⁻¹.mulVecLin
  have l : Slice.prefix F t ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change i.val < t at hi
    change (F⁻¹ *ᵥ F.col i) j = 0
    rw [← Matrix.mulVec_single_one F i,mulVec_mulVec,nonsing_inv_mul _ hf,one_mulVec]
    exact Pi.single_eq_of_ne (show j ≠ i by omega) _
  exact l h

private theorem expand {l : ℕ} (Z : Mat n l) (c : Fin l → ℂ) :
    Z *ᵥ c = ∑ i, c i • Z.col i := by
  ext j
  simp [Matrix.mulVec_apply_eq_sum,Finset.sum_apply,mul_comm]

private theorem coeff (hf : IsUnit F.det) (h : Chart p X) (c : Fin k → ℂ) (i : Fin k) :
    (F⁻¹ *ᵥ (F * X) *ᵥ c) (p i) = c i := by
  rw [mulVec_mulVec,← Matrix.mul_assoc,nonsing_inv_mul _ hf, Matrix.one_mul]
  change (X.submatrix p id *ᵥ c) i = _
  rw [show X.submatrix p id = 1 from h,one_mulVec]

theorem chart_rank (hf : IsUnit F.det) (mp : StrictMono p) (h : Chart p X)
    {i : Fin k} {t : ℕ}
    (hit : i.val + 1 ≤ finrank ℂ ↥(cols (F * X) ⊓ Slice.prefix F t)) :
    (p i).val < t := by
  by_contra! bad
  let M := F * X
  let Z := M.submatrix id (Fin.castLE i.isLt.le)
  have small : cols M ⊓ Slice.prefix F t ≤ cols Z := by
    intro v hv
    have hm := hv.1
    rw [cols,← Matrix.range_mulVecLin] at hm
    obtain ⟨c,rfl⟩ := hm
    rw [mulVecLin_apply,expand]
    apply Submodule.sum_mem
    intro j _
    by_cases lt : j < i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (show M.col j ∈ Set.range Z.col from
        ⟨⟨j.val,lt⟩,rfl⟩))
    have e := prefix_zero hf hv.2 (bad.trans (mp.monotone (le_of_not_gt lt)))
    change (F⁻¹ *ᵥ (F * X) *ᵥ c) (p j) = 0 at e
    rw [coeff hf h] at e
    rw [e,zero_smul]
    exact Submodule.zero_mem _
  have hi := hit.trans (Submodule.finrank_mono small)
  rw [cols_dim] at hi
  have b := hi.trans Z.rank_le_card_width
  rw [Fintype.card_fin] at b
  exact Nat.not_succ_le_self _ b

theorem upper_rank (hf : IsUnit F.det) (mp : StrictMono p) (hu : Upper p X)
    (i : Fin k) (t : ℕ) :
    i.val + 1 ≤ finrank ℂ ↥(cols (F * X) ⊓ Slice.prefix F t) ↔ (p i).val < t := by
  refine ⟨chart_rank hf mp hu.1, fun lt => ?_⟩
  let f := Fin.castLE i.isLt
  have li : LinearIndependent ℂ (F * X).col := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank, Matrix.finrank_span_range_col,Matrix.rank_mul_eq_right_of_isUnit_det _ _ hf,
      hu.1.rank,Fintype.card_fin]
  have small : Submodule.span ℂ (Set.range ((F * X).col ∘ f)) ≤
      cols (F * X) ⊓ Slice.prefix F t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨Submodule.subset_span ⟨f j,rfl⟩,?_⟩
    rw [Function.comp_apply,Matrix.col_mul_eq_mulVec_col,expand]
    apply Submodule.sum_mem
    intro r _
    by_cases hr : r.val < t
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r,hr,rfl⟩)
    have le : f j ≤ i := Nat.le_of_lt_succ j.isLt
    have b : (p (f j)).val < t := lt_of_le_of_lt (mp.monotone le) lt
    rw [Matrix.col_apply,hu.2 _ _ (show p (f j) < r from b.trans_le (not_lt.mp hr)),
      zero_smul]
    exact Submodule.zero_mem _
  have h := Submodule.finrank_mono small
  rwa [finrank_span_eq_card (li.comp f (Fin.castLE_injective _)),Fintype.card_fin] at h

theorem col_eq (hf : IsUnit F.det) (nz : minor p (F⁻¹ * X) ≠ 0) :
    cols (F * normAt p (F⁻¹ * X)) = cols X := by
  have d : IsUnit ((F⁻¹ * X).submatrix p id).det := isUnit_iff_ne_zero.mpr nz
  rw [normAt,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hf,
    Matrix.one_mul,cols_mul_unit _ (unit_inv d)]

theorem rank_normalized (hf : IsUnit F.det) (mp : StrictMono p)
    (nz : minor p (F⁻¹ * X) ≠ 0) (hu : Upper p (normAt p (F⁻¹ * X)))
    (i : Fin k) (t : ℕ) :
    i.val + 1 ≤ finrank ℂ ↥(cols X ⊓ Slice.prefix F t) ↔ (p i).val < t := by
  have h := upper_rank hf mp hu i t
  rwa [col_eq hf nz] at h

end ThreePlane.Compute.LR.Diag
