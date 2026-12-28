module

public import ThreeGlobal.ExchangeLRDiag

/-!
# Normalization by a maximal minor

Replacing a single row of a chart minor gives the corresponding
entry of the normalized matrix. This formula controls both the size
and support of chart coordinates.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Diag

open Matrix PairSystem Module

variable {n k : ℕ} {p q : Fin k → Fin n} {X Y : Mat n k}

theorem Chart.entry (h : Chart p X) (i j : Fin k) :
    X (p i) j = if i = j then 1 else 0 := by
  change X.submatrix p id i j = _
  rw [show X.submatrix p id = 1 from h, Matrix.one_apply]

theorem Chart.one (h : Chart p X) : minor p X = 1 := by
  unfold minor
  rw [show X.submatrix p id = 1 from h, Matrix.det_one]

theorem Chart.nz (h : Chart p X) : minor p X ≠ 0 := by rw [h.one]; exact one_ne_zero

theorem minor_injective (h : minor p X ≠ 0) : Function.Injective p := by
  intro i j he
  by_contra ne
  exact h (Matrix.det_zero_of_row_eq ne (funext fun r => by simp only [Matrix.submatrix_apply,he]))

theorem rank_of_minor (h : minor p X ≠ 0) : X.rank = k := by
  have lo := X.rank_submatrix_le p id
  have hi := X.rank_le_card_width
  rw [Matrix.rank_of_det_ne_zero h,Fintype.card_fin] at lo
  rw [Fintype.card_fin] at hi
  exact le_antisymm hi lo

theorem Chart.rank (h : Chart p X) : X.rank = k := rank_of_minor h.nz

theorem Chart.unique (h : Chart p X) (g : Chart p Y) (eq : cols X = cols Y) : X = Y :=
  Normal.normalized_unique h.entry g.entry eq

theorem submatrix_mul (p : Fin k → Fin n) (X : Mat n k) (W : Mat k k) :
    (X * W).submatrix p id = X.submatrix p id * W := by
  rw [Matrix.submatrix_mul _ _ p id _ Function.bijective_id, Matrix.submatrix_id_id]

theorem minor_mul (p : Fin k → Fin n) (X : Mat n k) (W : Mat k k) :
    minor p (X * W) = minor p X * W.det := by
  rw [minor,submatrix_mul,Matrix.det_mul,minor]

theorem normAt_chart (h : minor p X ≠ 0) : Chart p (normAt p X) := by
  rw [Chart,normAt,submatrix_mul]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)

theorem normAt_mul (h : minor p X ≠ 0) : normAt p X * X.submatrix p id = X := by
  rw [normAt,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),Matrix.mul_one]

theorem normAt_cols (h : minor p X ≠ 0) : cols (normAt p X) = cols X := by
  apply le_antisymm (Normal.columns_le ..)
  have w := Normal.columns_le (normAt p X) (X.submatrix p id)
  rwa [normAt_mul h] at w

theorem normAt_self (h : Chart p X) : normAt p X = X :=
  (normAt_chart h.nz).unique h (normAt_cols h.nz)

theorem cols_mul_unit (X : Mat n k) {W : Mat k k} (h : IsUnit W.det) :
    cols (X * W) = cols X := by
  apply le_antisymm (Normal.columns_le ..)
  have e := Normal.columns_le (X * W) W⁻¹
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.mul_one] at e

theorem normAt_entry (h : minor p X ≠ 0) (j : Fin n) (i : Fin k) :
    normAt p X j i = minor (Function.update p i j) X / minor p X := by
  have he : (normAt p X).submatrix p id = 1 := normAt_chart h
  have hu : (normAt p X).submatrix (Function.update p i j) id =
      (1 : Mat k k).updateRow i (normAt p X j) := by
    rw [← he]
    ext a b
    simp only [updateRow_apply, submatrix_apply, Function.update_apply]
    split <;> rfl
  have hd : minor (Function.update p i j) (normAt p X) = normAt p X j i := by
    rw [minor, hu, ← cramer_transpose_apply, transpose_one, cramer_one]
    rfl
  apply (eq_div_iff h).mpr
  have e := congrArg (minor (Function.update p i j)) (normAt_mul h)
  rw [minor_mul, hd] at e
  exact e

theorem continuous_minor (p : Fin k → Fin n) : Continuous (minor p) :=
  (continuous_id.matrix_submatrix p id).matrix_det

theorem continuousAt_normAt (h : minor p X ≠ 0) : ContinuousAt (normAt p) X := by
  have hc : ContinuousAt Ring.inverse (X.submatrix p id).det := by
    simp_rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ h
  have hinv : ContinuousAt (fun Z : Mat n k => (Z.submatrix p id)⁻¹) X :=
    (continuousAt_matrix_inv _ hc).comp (f := fun Z : Mat n k => Z.submatrix p id)
      (continuous_id.matrix_submatrix p id).continuousAt
  have hmul : Continuous (fun z : Mat n k × Mat k k => z.1 * z.2) :=
    continuous_fst.matrix_mul continuous_snd
  exact hmul.continuousAt.comp (f := fun Z : Mat n k => (Z, (Z.submatrix p id)⁻¹))
    (continuousAt_id.prodMk hinv)

theorem exists_minor (h : X.rank = k) : ∃ p, minor p X ≠ 0 := by
  obtain ⟨s, t, ht⟩ := ThreePlane.Bridge.pivot_of_rank h
  have hf : Function.Injective t := by
    intro a b he
    by_contra hne
    apply ht
    exact Matrix.det_zero_of_column_eq hne (fun _ => by rw [submatrix_apply, submatrix_apply, he])
  let e := Equiv.ofBijective t (Finite.injective_iff_bijective.mp hf)
  have he := Matrix.det_permute' e (X.submatrix s id)
  refine ⟨s, fun hz => ht ?_⟩
  unfold minor at hz
  rw [hz, mul_zero] at he
  exact he

theorem bounded (h : X.rank = k) : ∃ p, minor p X ≠ 0 ∧ ∀ j i, ‖normAt p X j i‖ ≤ 1 := by
  obtain ⟨a,ha⟩ := exists_minor h
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ (fun s => ‖minor s X‖)
    (Finset.univ_nonempty_iff.mpr ⟨a⟩)
  have pos := lt_of_lt_of_le (norm_pos_iff.mpr ha) (hp a (Finset.mem_univ _))
  have nz := norm_pos_iff.mp pos
  refine ⟨p,nz,fun j i => ?_⟩
  rw [normAt_entry nz,norm_div,div_le_one pos]
  exact hp _ (Finset.mem_univ _)

end ThreePlane.Compute.LR.Diag
