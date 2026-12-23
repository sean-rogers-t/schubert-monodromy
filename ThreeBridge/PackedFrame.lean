module

public import ThreeBridge.PackedCell

/-!
# Complete matrix frames for sparse parametrizations

The first k columns of a single invertible matrix represent the local
plane. A second invertible matrix per flag has sparse first k columns.
All matrices and the recovery formula live in the original local ring.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module Matrix ThreePlane.Affine ThreePlane.Frame Schubert.Descent

variable {A D K ι : Type*} [CommRing A] [CommRing D] [Field K] {n k m : ℕ}

def frontCols (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin k) A :=
  T.submatrix id (Fin.castLE hk)

def frontMatrix (A : Type*) [CommRing A] (hk : k ≤ n) : Matrix (Fin n) (Fin k) A :=
  pivotInclusion A (Fin.castLE hk)

def padBlock (hk : k ≤ n) (B : Matrix (Fin k) (Fin k) A) : Matrix (Fin n) (Fin n) A :=
  1 + frontMatrix A hk * (B - 1) * (frontMatrix A hk)ᵀ

theorem mul_frontMatrix (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) A) :
    T * frontMatrix A hk = frontCols hk T := by
  ext i j
  exact congrFun (T.mulVec_single_one (Fin.castLE hk j)) i

theorem frontMatrix_transpose (A : Type*) [CommRing A] (hk : k ≤ n) :
    (frontMatrix A hk)ᵀ * frontMatrix A hk = 1 := by
  ext i j
  have h := congrFun ((frontMatrix A hk)ᵀ.mulVec_single_one (Fin.castLE hk j)) i
  change ((frontMatrix A hk)ᵀ * frontMatrix A hk) i j =
    frontMatrix A hk (Fin.castLE hk j) i at h
  rw [h, Matrix.one_apply]
  simp [frontMatrix, pivotInclusion, Pi.single_apply, (Fin.castLE_injective hk).eq_iff, eq_comm]

theorem padBlock_front (hk : k ≤ n) (B : Matrix (Fin k) (Fin k) A) :
    padBlock hk B * frontMatrix A hk = frontMatrix A hk * B := by
  rw [padBlock, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, frontMatrix_transpose,
    Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]

theorem padBlock_mul (hk : k ≤ n) (B C : Matrix (Fin k) (Fin k) A) :
    padBlock hk B * padBlock hk C = padBlock hk (B * C) := by
  rw [show padBlock hk C = 1 + frontMatrix A hk * (C - 1) * (frontMatrix A hk)ᵀ from rfl,
    Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    padBlock_front, Matrix.mul_assoc _ B, Matrix.mul_sub, Matrix.mul_one]
  unfold padBlock
  rw [add_assoc, ← Matrix.add_mul, ← Matrix.mul_add, sub_add_sub_cancel']

theorem padBlock_one (A : Type*) [CommRing A] (hk : k ≤ n) :
    padBlock hk (1 : Matrix (Fin k) (Fin k) A) = 1 := by
  simp [padBlock]

theorem padBlock_unit (hk : k ≤ n) {B : Matrix (Fin k) (Fin k) A} (hu : IsUnit B) :
    IsUnit (padBlock hk B) := by
  have hb := (Matrix.isUnit_iff_isUnit_det B).mp hu
  exact ⟨⟨padBlock hk B, padBlock hk B⁻¹,
    by rw [padBlock_mul, Matrix.mul_nonsing_inv _ hb, padBlock_one],
    by rw [padBlock_mul, Matrix.nonsing_inv_mul _ hb, padBlock_one]⟩,rfl⟩

theorem frontCols_mul (hk : k ≤ n) (T U : Matrix (Fin n) (Fin n) A) :
    frontCols hk (T * U) = T * frontCols hk U := by
  rw [← mul_frontMatrix, ← mul_frontMatrix, Matrix.mul_assoc]

theorem frontCols_padBlock (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) A)
    (B : Matrix (Fin k) (Fin k) A) :
    frontCols hk (T * padBlock hk B) = frontCols hk T * B := by
  rw [← mul_frontMatrix, ← mul_frontMatrix, Matrix.mul_assoc, padBlock_front, Matrix.mul_assoc]

theorem frontMatrix_map (hk : k ≤ n) (f : A →+* D) :
    (frontMatrix A hk).map f = frontMatrix D hk := by
  ext i j
  simp [frontMatrix, pivotInclusion, Pi.single_apply, apply_ite f]

theorem frontCols_map (hk : k ≤ n) (T : Matrix (Fin n) (Fin n) A) (f : A →+* D) :
    (frontCols hk T).map f = frontCols hk (T.map f) := rfl

theorem padBlock_map (hk : k ≤ n) (B : Matrix (Fin k) (Fin k) A) (f : A →+* D) :
    (padBlock hk B).map f = padBlock hk (B.map f) := by
  have he : (frontMatrix A hk)ᵀ.map f = (frontMatrix D hk)ᵀ :=
    congrArg Matrix.transpose (frontMatrix_map hk f)
  simp [padBlock, Matrix.map_mul, Matrix.map_add, Matrix.map_sub, Matrix.map_one,
    he, frontMatrix_map]

/-- Split off the standard first k coordinates. -/
def frameSplit (A : Type*) [CommRing A] (hn : n = k + m) :
    (Fin n → A) ≃ₗ[A] ((Fin k → A) × (Fin m → A)) :=
  (LinearEquiv.funCongrLeft A A
    (finSumFinEquiv.trans (finCongr hn.symm))).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin m) A A)

theorem frameSplit_front (A : Type*) [CommRing A] (hn : n = k + m) (hk : k ≤ n) :
    (frameSplit A hn).toLinearMap.comp (frontMatrix A hk).mulVecLin =
      LinearMap.inl A (Fin k → A) (Fin m → A) := by
  subst n
  apply (Pi.basisFun A (Fin k)).ext
  intro j
  rw [Pi.basisFun_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  apply Prod.ext
  · funext i
    change (Pi.single (Fin.castLE hk j) 1 : Fin (k+m) → A) (Fin.castLE hk i) =
      (Pi.single j 1 : Fin k → A) i
    simp [Pi.single_apply, (Fin.castLE_injective hk).eq_iff]
  · funext i
    change (Pi.single (Fin.castLE hk j) 1 : Fin (k+m) → A) (Fin.natAdd k i) = 0
    apply Pi.single_eq_of_ne
    intro h
    have hv : k + i.val = j.val := congrArg Fin.val h
    omega

theorem matrix_of_equiv_unit (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) :
    IsUnit e.toLinearMap.toMatrix' := by
  refine ⟨⟨_,e.symm.toLinearMap.toMatrix',?_,?_⟩,rfl⟩
  · rw [← LinearMap.toMatrix'_comp, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id
      from LinearMap.ext e.apply_symm_apply, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id
      from LinearMap.ext e.symm_apply_apply, LinearMap.toMatrix'_id]

theorem raw_frame [IsLocalRing A] (hn : n = k + m) (hk : k ≤ n)
    (P : Plane A (Fin n) (Fin 0) m) :
    ∃ T : Matrix (Fin n) (Fin n) A, IsUnit T ∧
      (frontCols hk T).mulVecLin.range = Grass.raw P := by
  obtain ⟨e,he⟩ := raw_framing hn P
  let t := (frameSplit A hn).trans e
  refine ⟨t.toLinearMap.toMatrix', matrix_of_equiv_unit t, ?_⟩
  have hT : t.toLinearMap.toMatrix'.mulVecLin = t.toLinearMap :=
    LinearMap.ext (LinearMap.toMatrix'_mulVec _)
  rw [← mul_frontMatrix, Matrix.mulVecLin_mul, hT]
  change (e.toLinearMap.comp
    ((frameSplit A hn).toLinearMap.comp (frontMatrix A hk).mulVecLin)).range = _
  rw [frameSplit_front]
  exact he

variable {P : Plane A (Fin n) (Fin 0) m} {v : CellRing K ι n →+* A}
    {a : ι → Fin k → ℕ} {y : ι × Fin n × Fin n → A}

theorem complete_sparse_frame (hk : k ≤ n) {T : Matrix (Fin n) (Fin n) A} (ht : IsUnit T)
    (h : AdaptedTo y a m (frontCols hk T)) :
    ∃ (B : ι → Matrix (Fin k) (Fin k) A) (S : ι → Matrix (Fin n) (Fin n) A),
      (∀ i, IsUnit (B i)) ∧ (∀ i, IsUnit (S i)) ∧
      (∀ i, SparseAt (prescribedPivots m (a i)) (frontCols hk (S i))) ∧
      ∀ i, cellMatrix y i = T * padBlock hk (B i) * (S i)⁻¹ := by
  unfold AdaptedTo at h
  choose B hb hz using h
  let S := fun i => (cellMatrix y i).adjugate * (T * padBlock hk (B i))
  have hu (i) : IsUnit (S i) := by
    have ha : IsUnit (cellMatrix y i).adjugate :=
      ⟨⟨(cellMatrix y i).adjugate, cellMatrix y i,
        by rw [Matrix.adjugate_mul,cellMatrix_det,one_smul],
        by rw [Matrix.mul_adjugate,cellMatrix_det,one_smul]⟩,rfl⟩
    exact ha.mul (ht.mul (padBlock_unit hk (hb i)))
  refine ⟨B,S,hb,hu,?_,?_⟩
  · intro i
    unfold S
    rw [frontCols_mul, frontCols_padBlock, ← Matrix.mul_assoc]
    exact hz i
  · intro i
    have he : cellMatrix y i * S i = T * padBlock hk (B i) := by
      unfold S
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, cellMatrix_det, one_smul, Matrix.one_mul]
    rw [← he, Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp (hu i))]

/-- Every local solution above a height-one point is represented by a
common ambient frame and one sparse frame per flag. -/
theorem packed_frame_height_one [IsLocalRing A] [CharZero K] [Fintype ι]
    (shape : Shape a n m) (hk : k ≤ n)
    (ht : (RingHom.ker ((IsLocalRing.residue A).comp v)).height = 1)
    (h : RowCuts (baseRows (universalRows K n a m) v) (Grass.raw P)) :
    ∃ (T : Matrix (Fin n) (Fin n) A) (B : ι → Matrix (Fin k) (Fin k) A)
      (S : ι → Matrix (Fin n) (Fin n) A),
      IsUnit T ∧ (frontCols hk T).mulVecLin.range = Grass.raw P ∧
      (∀ i, IsUnit (B i)) ∧ (∀ i, IsUnit (S i)) ∧
      (∀ i, SparseAt (prescribedPivots m (a i)) (frontCols hk (S i))) ∧
      ∀ i, cellMatrix (v ∘ cellParameters K ι n) i = T * padBlock hk (B i) * (S i)⁻¹ := by
  obtain ⟨T,hu,hx⟩ := raw_frame shape.size hk P
  obtain ⟨B,S,hb,hs,hz,he⟩ :=
    complete_sparse_frame hk hu (adapted_height_one shape ht h hx)
  exact ⟨T,B,S,hu,hx,hb,hs,hz,he⟩

end ThreePlane.Bridge

