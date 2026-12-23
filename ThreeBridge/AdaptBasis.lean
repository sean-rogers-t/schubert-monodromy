module

public import ThreeBridge.Adapt
public import ThreePlane.ExactRows

/-!
# One adapted invertible matrix for a sequence of rank bounds

Independent representatives in the residue kernels lift column by column.
The rank bounds suffice to choose the residue basis even without nesting.
For suffix matrices this gives precisely the prescribed zero pattern.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module Matrix ThreePlane.Affine

variable {A L I : Type*} [CommRing A] [Field L] {n k : ℕ}
  {M : Fin k → Matrix I (Fin k) A} {ρ : A →+* L}

section Kernels

variable [Finite I] [IsLocalHom ρ]

/-- Lift any specified adapted residue basis to an invertible matrix. -/
theorem lift_adapted_basis (hρ : Function.Surjective ρ)
    (hm : ∀ j, VanishingMinors (k - (j.val + 1) + 1) (M j))
    (hr : ∀ j, ((M j).map ρ).rank = k - (j.val + 1))
    {y : Fin k → Fin k → L} (hi : LinearIndependent L y)
    (hy : ∀ j, (M j).map ρ *ᵥ y j = 0) :
    ∃ B : Matrix (Fin k) (Fin k) A, IsUnit B ∧
      (∀ j, ρ ∘ B.col j = y j) ∧ ∀ j, M j *ᵥ B.col j = 0 := by
  choose x hx hz using fun j => lift_kernel_of_rank hρ (hm j) (hr j) (hy j)
  let B : Matrix (Fin k) (Fin k) A := Matrix.of fun i j => x j i
  refine ⟨B, ?_, hx, hz⟩
  have he : (ρ.mapMatrix B).col = y := funext hx
  rw [Matrix.isUnit_iff_isUnit_det]
  apply isUnit_of_map_unit ρ
  rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit, he]
  exact hi

theorem adapted_matrix (hρ : Function.Surjective ρ)
    (hm : ∀ j, VanishingMinors (k - (j.val + 1) + 1) (M j))
    (hr : ∀ j, ((M j).map ρ).rank = k - (j.val + 1)) :
    ∃ B : Matrix (Fin k) (Fin k) A, IsUnit B ∧ ∀ j, M j *ᵥ B.col j = 0 := by
  let K := fun j => ((M j).map ρ).mulVecLin.ker
  have hd (j : Fin k) : j.val + 1 ≤ finrank L (K j) := by
    have h := ((M j).map ρ).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin, hr, finrank_pi, Fintype.card_fin] at h
    unfold K
    omega
  obtain ⟨_, hi, hy⟩ := exists_independent_rows hd
  obtain ⟨B,hu,_,hz⟩ := lift_adapted_basis hρ hm hr hi hy
  exact ⟨B,hu,hz⟩

end Kernels

/-- Rows before threshold p are zero. Rows from p onward are unchanged. -/
def suffix (C : Matrix (Fin n) (Fin k) A) (p : ℕ) : Matrix (Fin n) (Fin k) A :=
  Matrix.of fun i j => if i.val < p then 0 else C i j

theorem suffix_mulVec (C : Matrix (Fin n) (Fin k) A) (p : ℕ) (x : Fin k → A) (i : Fin n) :
    (suffix C p *ᵥ x) i = if i.val < p then 0 else (C *ᵥ x) i := by
  by_cases h : i.val < p <;> simp [suffix, Matrix.mulVec, dotProduct, h]

theorem suffix_zero_iff (C : Matrix (Fin n) (Fin k) A) (p : ℕ) (x : Fin k → A) :
    suffix C p *ᵥ x = 0 ↔ ∀ i : Fin n, p ≤ i.val → (C *ᵥ x) i = 0 := by
  constructor
  · intro h i hi
    simpa [suffix_mulVec, not_lt.mpr hi] using congrFun h i
  · intro h
    funext i
    rw [suffix_mulVec]
    split
    · rfl
    · exact h i (by omega)

variable {C : Matrix (Fin n) (Fin k) A} {p : Fin k → ℕ}

theorem adapted_suffix_of_surjective [IsLocalHom ρ] (hρ : Function.Surjective ρ)
    (hm : ∀ j, VanishingMinors (k - (j.val + 1) + 1) (suffix C (p j)))
    (hr : ∀ j, ((suffix C (p j)).map ρ).rank = k - (j.val + 1)) :
    ∃ B : Matrix (Fin k) (Fin k) A, IsUnit B ∧
      ∀ j i, p j ≤ i.val → (C * B) i j = 0 := by
  obtain ⟨B,hu,hz⟩ := adapted_matrix (M := fun j => suffix C (p j)) hρ hm hr
  exact ⟨B,hu,fun j => (suffix_zero_iff _ _ _).mp (hz j)⟩

/-- Any field-valued local map detects the same matrix rank as the
residue field, regardless of whether it is surjective. -/
theorem rank_le_of_local {E : Type*} [Field E] [Finite I] [IsLocalHom ρ]
    (f : A →+* E) (N : Matrix I (Fin k) A) : (N.map ρ).rank ≤ (N.map f).rank := by
  obtain ⟨s,t,hu⟩ := unit_minor_of_rank (M := N) (ρ := ρ) rfl
  have hd := (hu.map f).ne_zero
  rw [RingHom.map_det_submatrix] at hd
  have he := (N.map f).rank_submatrix_le s t
  rwa [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at he

theorem residue_rank_eq [IsLocalRing A] [Finite I] (ρ : A →+* L) [IsLocalHom ρ]
    (N : Matrix I (Fin k) A) : (N.map (IsLocalRing.residue A)).rank = (N.map ρ).rank :=
  le_antisymm (rank_le_of_local ρ N) (rank_le_of_local (IsLocalRing.residue A) N)

theorem adapted_matrix_local [IsLocalRing A] [Finite I] [IsLocalHom ρ]
    (hm : ∀ j, VanishingMinors (k - (j.val + 1) + 1) (M j))
    (hr : ∀ j, ((M j).map ρ).rank = k - (j.val + 1)) :
    ∃ B : Matrix (Fin k) (Fin k) A, IsUnit B ∧ ∀ j, M j *ᵥ B.col j = 0 :=
  adapted_matrix IsLocalRing.residue_surjective hm (fun j => (residue_rank_eq ρ _).trans (hr j))

/-- The sparse normal form exists over the local ring itself. Exact ranks
may be checked in any field extension of its residue field. -/
theorem adapted_suffix [IsLocalRing A] [IsLocalHom ρ]
    (hm : ∀ j, VanishingMinors (k - (j.val + 1) + 1) (suffix C (p j)))
    (hr : ∀ j, ((suffix C (p j)).map ρ).rank = k - (j.val + 1)) :
    ∃ B : Matrix (Fin k) (Fin k) A, IsUnit B ∧
      ∀ j i, p j ≤ i.val → (C * B) i j = 0 :=
  adapted_suffix_of_surjective IsLocalRing.residue_surjective hm
    (fun j => (residue_rank_eq ρ _).trans (hr j))

end ThreePlane.Bridge

