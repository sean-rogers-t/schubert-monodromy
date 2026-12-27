module

public import ThreeBridge.RowsUniversal

/-!
# Duality on the full flag cell

Represent the dual flag by reversing the order of the columns of the
inverse transpose and reversing the ambient coordinates. On the lower
unitriangular cell the determinant is one, so the adjugate gives a
polynomial formula. The involution and pairing identities hold over
any commutative ring for matrices of determinant one.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Duality

open ThreePlane.Bridge ThreePlane.Frame MvPolynomial

variable {A B ι : Type*} [CommRing A] [CommRing B] {n : ℕ}

/-- Reversed adjugate transpose. For determinant one these are the dual
columns in reverse order, in the reversed dual basis. -/
def dualMatrix (M : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  M.adjugate.transpose.submatrix Fin.revPerm Fin.revPerm

theorem dualMatrix_apply (M : Matrix (Fin n) (Fin n) A) (r j : Fin n) :
    dualMatrix M r j = M.adjugate j.rev r.rev := rfl

theorem dualMatrix_dualMatrix {M : Matrix (Fin n) (Fin n) A} (hM : M.det = 1) :
    dualMatrix (dualMatrix M) = M := by
  have h := Matrix.det_smul_adjugate_adjugate M
  rw [hM, one_pow, one_smul, one_smul] at h
  ext r j
  rw [dualMatrix_apply, dualMatrix, Matrix.adjugate_submatrix_equiv_self,
    ← Matrix.adjugate_transpose, h]
  change M r.rev.rev j.rev.rev = M r j
  rw [Fin.rev_rev, Fin.rev_rev]

theorem dualMatrix_map (f : A →+* B) (M : Matrix (Fin n) (Fin n) A) :
    f.mapMatrix (dualMatrix M) = dualMatrix (f.mapMatrix M) := by
  ext r j
  rw [dualMatrix_apply, ← f.map_adjugate]
  rfl

theorem dualMatrix_pair {M : Matrix (Fin n) (Fin n) A} (hM : M.det = 1)
    (j l : Fin n) :
    (∑ r, M r j * dualMatrix M r.rev l) = if j = l.rev then 1 else 0 := by
  have h := Matrix.adjugate_mul M
  rw [hM, one_smul] at h
  simp_rw [dualMatrix_apply, Fin.rev_rev, mul_comm (M _ j)]
  rw [← Matrix.mul_apply, h, Matrix.one_apply]
  simp only [(eq_comm : l.rev = j ↔ j = l.rev)]

/-- The entries on and above the diagonal of the inverse are fixed.
Use the product with the original matrix and induct on the row. -/
theorem cellMatrix_adjugate_of_le (y : ι × Fin n × Fin n → A) (i : ι)
    (r j : Fin n) (hrj : r ≤ j) :
    (cellMatrix y i).adjugate r j = if r = j then 1 else 0 := by
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    have h : (cellMatrix y i * (cellMatrix y i).adjugate) r j =
        if r = j then 1 else 0 := by
      rw [Matrix.mul_adjugate, cellMatrix_det, one_smul, Matrix.one_apply]
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem r (Finset.mem_univ r)] at h
    · have hd : cellMatrix y i r r = 1 := by simp [cellMatrix]
      rwa [hd, one_mul] at h
    · intro k _ hkr
      rcases lt_or_gt_of_ne hkr with hlt | hgt
      · have hkj := lt_of_lt_of_le hlt hrj
        rw [ih k hlt hkj.le, ite_eq_right hkj.ne, mul_zero]
      · have hz : cellMatrix y i r k = 0 := by
          simp [cellMatrix, not_lt.mpr hgt.le, hkr]
        rw [hz, zero_mul]

/-- The reversed adjugate transpose remains a cell matrix. To construct
it by substitution it suffices to specify its strict lower entries. -/
theorem cellMatrix_dual (y z : ι × Fin n × Fin n → A)
    (h : ∀ t : ↥(strictIndices ι n), z t.val =
      dualMatrix (cellMatrix y t.val.1) t.val.2.2 t.val.2.1) (i : ι) :
    cellMatrix z i = dualMatrix (cellMatrix y i) := by
  ext r j
  by_cases hjr : j < r
  · simp only [cellMatrix, Matrix.of_apply, ite_eq_left hjr]
    exact h ⟨(i,j,r), hjr⟩
  · rw [dualMatrix_apply, cellMatrix_adjugate_of_le _ _ _ _ (Fin.rev_le_rev.mpr (le_of_not_gt hjr))]
    simp [cellMatrix, hjr, Fin.rev_inj]

/-- Pull back the variables of the full flag cell along duality. -/
def chartHom (K ι : Type*) [Field K] (n : ℕ) :
    CellRing K ι n →ₐ[K] CellRing K ι n :=
  aeval fun t : ↥(strictIndices ι n) =>
    dualMatrix (cellMatrix (cellParameters K ι n) t.val.1) t.val.2.2 t.val.2.1

theorem chartHom_matrix (K : Type*) [Field K] (i : ι) :
    (chartHom K ι n).toRingHom.mapMatrix (cellMatrix (cellParameters K ι n) i) =
      dualMatrix (cellMatrix (cellParameters K ι n) i) := by
  rw [cellMatrix_map]
  apply cellMatrix_dual
  intro t
  rw [Function.comp_apply, cellParameters_strict]
  exact aeval_X _ _

theorem chartHom_comp (K ι : Type*) [Field K] (n : ℕ) :
    (chartHom K ι n).comp (chartHom K ι n) = AlgHom.id K (CellRing K ι n) := by
  apply MvPolynomial.algHom_ext
  intro t
  let G := cellMatrix (cellParameters K ι n) t.val.1
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  have hx : chartHom K ι n (X t) = dualMatrix G t.val.2.2 t.val.2.1 := aeval_X _ _
  rw [hx]
  change (chartHom K ι n).toRingHom.mapMatrix (dualMatrix G) t.val.2.2 t.val.2.1 = _
  unfold G
  rw [dualMatrix_map, chartHom_matrix, dualMatrix_dualMatrix (cellMatrix_det _ _),
    ← cellParameters_strict K t]
  exact ite_eq_left t.property

/-- The automorphism of the coordinate ring induced by duality on the full flag cell. -/
def chartEquiv (K ι : Type*) [Field K] (n : ℕ) :
    CellRing K ι n ≃ₐ[K] CellRing K ι n :=
  AlgEquiv.ofAlgHom (chartHom K ι n) (chartHom K ι n)
    (chartHom_comp K ι n) (chartHom_comp K ι n)

theorem chartEquiv_involutive (K ι : Type*) [Field K] (n : ℕ) :
    Function.Involutive (chartEquiv K ι n) :=
  (chartEquiv K ι n).symm_apply_apply

theorem chartEquiv_X (K : Type*) [Field K] (t : ↥(strictIndices ι n)) :
    chartEquiv K ι n (X t) =
      (cellMatrix (cellParameters K ι n) t.val.1).adjugate t.val.2.1.rev t.val.2.2.rev :=
  aeval_X _ _

theorem chartEquiv_matrix (K : Type*) [Field K] (i : ι) (r j : Fin n) :
    chartEquiv K ι n (cellMatrix (cellParameters K ι n) i r j) =
      dualMatrix (cellMatrix (cellParameters K ι n) i) r j :=
  congrArg (fun M => M r j) (chartHom_matrix (n := n) K i)

/-- The dual chart pairs the two full flags in opposite order. -/
theorem chartEquiv_pair (K : Type*) [Field K] (i : ι) (j l : Fin n) :
    (∑ r, cellMatrix (cellParameters K ι n) i r j *
      chartEquiv K ι n (cellMatrix (cellParameters K ι n) i r.rev l)) =
      if j = l.rev then 1 else 0 := by
  simp_rw [chartEquiv_matrix]
  exact dualMatrix_pair (cellMatrix_det _ _) _ _

/-- Specialization to the actual geometric generic point of the cell. -/
theorem geometricCell_eq_matrix (K : Type*) [Field K] (i : ι) (j r : Fin n) :
    geometricCell K ι n i j r =
      algebraMap (CellRing K ι n) (AlgebraicClosure (CellField K ι n))
        (cellMatrix (cellParameters K ι n) i r j) := by
  let F := CellField K ι n
  let E := AlgebraicClosure F
  let f := algebraMap (CellRing K ι n) E
  have h : cellOver E (cellVariables K ι n) = f ∘ cellParameters K ι n := by
    funext t
    unfold cellOver cellParameters
    rw [Function.comp_apply]
    split
    · exact (IsScalarTower.algebraMap_apply (CellRing K ι n) F E _).symm
    · exact (map_zero f).symm
  unfold geometricCell
  rw [← cellMatrix_columns, h, ← cellMatrix_map]
  rfl

end ThreePlane.Duality
