module

public import ThreeBridge.AdaptBasis
public import ThreeBridge.RowsCell

/-!
# Adapting a plane frame to the actual Schubert row equations

Over a local ring, take any k columns which satisfy the determinantal
equations and whose images span a k-plane at a field point above the
closed point. If the intersection ranks there are exact, each flag
admits an invertible change of those columns to the prescribed sparse
form. The field point need not be rational over the residue field.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module Matrix ThreePlane.Affine ThreePlane.Frame

variable {A L ι : Type*} [CommRing A] [Field L] {n k m : ℕ}

theorem ker_of_row_span {M : Fin n → Fin n → L} {U : Submodule L (Fin n → L)}
    (h : Submodule.span L (Set.range fun i => rowRead (M i)) = U.dualAnnihilator) :
    (Matrix.of M).mulVecLin.ker = U := by
  ext x
  have he (i) : rowRead (M i) x = ((Matrix.of M) *ᵥ x) i := rowRead_apply _ _
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    have ht : U.dualAnnihilator ≤ (LinearMap.applyₗ (R := L) (M₂ := L) x).ker := by
      rw [← h]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change rowRead (M i) x = 0
      rw [he, hx]
      rfl
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := U),
      Submodule.mem_dualCoannihilator]
    exact fun _ hf => ht hf
  · intro hx
    funext i
    rw [← he]
    apply (Submodule.mem_dualAnnihilator _).mp _ _ hx
    rw [← h]
    exact Submodule.subset_span ⟨i,rfl⟩

theorem rank_of_row_span {M : Fin n → Fin n → L} {U H : Submodule L (Fin n → L)}
    (h : Submodule.span L (Set.range fun i => rowRead (M i)) = U.dualAnnihilator)
    {X : Matrix (Fin n) (Fin k) L} (hx : X.mulVecLin.range = H) :
    ((Matrix.of M) * X).rank + finrank L ↥(H ⊓ U) = finrank L H := by
  rw [← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_mul, LinearMap.range_comp, hx]
  let f := (Matrix.of M).mulVecLin
  have hk : (f.domRestrict H).ker = (H ⊓ U).comap H.subtype := by
    ext x
    change x.val ∈ f.ker ↔ x.val ∈ H ∧ x.val ∈ U
    rw [show f.ker = U from ker_of_row_span h, and_iff_right x.property]
  have hf := (f.domRestrict H).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, hk, (Submodule.comapSubtypeEquivOfLe
    (show H ⊓ U ≤ H from inf_le_left)).finrank_eq] at hf
  exact hf

variable {P : (ι × Fin k) → Fin n → Fin n → A} {X : Matrix (Fin n) (Fin k) A}
  {W : Submodule A (Fin n → A)} {H : Submodule L (Fin n → L)}
  {g : ι → Frame L (Fin n)} {a : ι → Fin k → ℕ} {ρ : A →+* L}

theorem rowCuts_minors (h : RowCuts P W) (hx : ∀ j, X.col j ∈ W) (z : ι × Fin k) :
    VanishingMinors (Solution.bound k z + 1) (Matrix.of (P z) * X) := by
  intro i j
  have he : (Matrix.of (P z) * X).submatrix i j =
      Matrix.of fun u v => rowRead (P z (i u)) (X.col (j v)) := by
    ext u v
    exact (rowRead_apply _ _).symm
  rw [he]
  exact h z i (fun v => ⟨_,hx (j v)⟩)

theorem rowSpans_rank (hs : RowSpans g a m (fun z i j => ρ (P z i j)))
    (hx : (X.map ρ).mulVecLin.range = H) (hd : finrank L H = k)
    (he : ∀ i j, finrank L ↥(H ⊓ steps g a m i j) = j.val + 1) (z : ι × Fin k) :
    ((Matrix.of (P z) * X).map ρ).rank = Solution.bound k z := by
  rw [Matrix.map_mul]
  have hr := rank_of_row_span (hs z) hx
  rw [Solution.subspaces, he, hd] at hr
  exact Nat.eq_sub_of_add_eq hr

theorem adapted_rows [IsLocalRing A] [IsLocalHom ρ]
    (h : RowCuts P W) (hx : ∀ j, X.col j ∈ W)
    (hs : RowSpans g a m (fun z i j => ρ (P z i j)))
    (hx' : (X.map ρ).mulVecLin.range = H) (hd : finrank L H = k)
    (he : ∀ i j, finrank L ↥(H ⊓ steps g a m i j) = j.val + 1) (i : ι) :
    ∃ B : Matrix (Fin k) (Fin k) A, IsUnit B ∧
      ∀ j, (Matrix.of (P (i,j)) * X) *ᵥ B.col j = 0 :=
  adapted_matrix_local (M := fun j => Matrix.of (P (i,j)) * X)
    (fun j => rowCuts_minors h hx (i,j)) (fun j => rowSpans_rank hs hx' hd he (i,j))

theorem suffixRows_mul (G : Matrix (Fin n) (Fin n) A) (t : ℕ) (X : Matrix (Fin n) (Fin k) A) :
    Matrix.of (suffixRows G t) * X = suffix (G.adjugate * X) t := by
  ext i j
  by_cases h : i.val < t <;> simp [suffixRows, suffix, h, Matrix.mul_apply]

variable {y : ι × Fin n × Fin n → A}

theorem adapted_cell [IsLocalRing A] [IsLocalHom ρ]
    (h : RowCuts (cellRows y a m) W) (hx : ∀ j, X.col j ∈ W)
    (hx' : (X.map ρ).mulVecLin.range = H) (hd : finrank L H = k)
    (he : ∀ i j, finrank L ↥(H ⊓ steps (cellFrame (ρ ∘ y)) a m i j) = j.val + 1) (i : ι) :
    ∃ B : Matrix (Fin k) (Fin k) A, IsUnit B ∧
      ∀ j r, prescribedPivots m (a i) j ≤ r.val →
        ((cellMatrix y i).adjugate * X * B) r j = 0 := by
  obtain ⟨B,hu,hz⟩ := adapted_rows h hx (specialize_cellRows y a m ρ) hx' hd he i
  refine ⟨B,hu,fun j => ?_⟩
  have hj := hz j
  rw [cellRows, suffixRows_mul, suffix_zero_iff] at hj
  exact hj

/-- For a divisorial tuple of frames the exactness input is automatic.
The frames need only give the same flag steps as the reduced rows. -/
theorem adapted_divisorial {K : Type*} [Field K] [CharZero K] [Algebra K L] [Fintype ι]
    [IsLocalRing A] [IsLocalHom ρ] (shape : Shape a n m) (d : Divisorial K g)
    (h : RowCuts (cellRows y a m) W) (hx : ∀ j, X.col j ∈ W)
    (hx' : (X.map ρ).mulVecLin.range = H) (hs : Solution g a m H)
    (hg : steps (cellFrame (ρ ∘ y)) a m = steps g a m) (i : ι) :
    ∃ B : Matrix (Fin k) (Fin k) A, IsUnit B ∧
      ∀ j r, prescribedPivots m (a i) j ≤ r.val →
        ((cellMatrix y i).adjugate * X * B) r j = 0 :=
  adapted_cell h hx hx' hs.1 (by rw [hg]; exact exact_ranks shape d hs) i

end ThreePlane.Bridge

