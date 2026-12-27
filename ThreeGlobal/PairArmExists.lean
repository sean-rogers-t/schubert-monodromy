module

public import ThreeGlobal.PairArm

/-!
# From an adapted basis to a chain of split subspaces
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix Module ThreePlane.Frame ThreePlane.Bridge

variable {A L ι : Type} [CommRing A] [Field L] {n k m : ℕ}
    {a : ι → Fin k → ℕ}

def prefixSpace (Y : Matrix (Fin n) (Fin k) A) (j : Fin (k+1)) :
    Submodule A (Fin n → A) := (Y.submatrix id (initial j)).mulVecLin.range

theorem prefixSpace_good {Y : Matrix (Fin n) (Fin k) A} {E : Matrix (Fin k) (Fin n) A}
    (he : E * Y = 1) (j : Fin (k+1)) : Good j.val (prefixSpace Y j) := by
  refine ⟨_, leading j E, ?_, rfl⟩
  unfold leading
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, he]
  exact leading_firstCols_one j

theorem prefixSpace_mono (Y : Matrix (Fin n) (Fin k) A) : Monotone (prefixSpace Y) := by
  intro u v h
  unfold prefixSpace
  rw [range_mulVecLin, range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Fin.castLE h i,rfl⟩

theorem prefixSpace_le (Y : Matrix (Fin n) (Fin k) A) (j) : prefixSpace Y j ≤ Y.mulVecLin.range := by
  unfold prefixSpace
  rw [range_mulVecLin, range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨initial j i,rfl⟩

variable [Fintype ι] (s : Shape a n m)
    {H : Submodule A (Fin n → A)} {y : ι × Fin n × Fin n → A}
    {w : A →+* L} [IsLocalHom w] {V : Submodule L (Fin n → L)}

theorem chain_exists [IsLocalRing A] (gH : Good k H) (red : extend w H = V)
    (ex : ExactPlane a m (w ∘ y) V)
    (i : ι) (f : OpenArrows n A)
    (hf : ∀ j, (f.val.comp j).mulVecLin.range = (firstCols j (cellMatrix y i)).mulVecLin.range)
    (hc : RowCuts (cellRows y a m) H) :
    Nonempty (Chain (heights s i) f.val H) := by
  obtain ⟨X,D,hd,rfl⟩ := gH
  rw [extend_range] at red
  obtain ⟨B,hu,hz⟩ := adapted_cell hc (X := X)
    (fun j => ⟨Pi.single j 1, Matrix.mulVec_single_one X j⟩) red ex.1 ex.2 i
  let Y := X * B
  have hy : B⁻¹ * D * Y = 1 := by
    unfold Y
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hd, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
  let r : Fin (n+1) → Fin (k+1) :=
    fun j => ⟨heights s i j, Nat.lt_succ_of_le (count_le _ _)⟩
  refine chain_of_images f (fun j => prefixSpace Y (r j)) (fun j => prefixSpace_good hy (r j))
    (fun _ _ h => prefixSpace_mono Y (show r _ ≤ r _ from count_mono (mark s i) h))
    (fun j => (prefixSpace_le _ _).trans (range_change_basis X hu).le) ?_
  intro j
  rw [hf, prefixSpace, range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  let b := initial (r j) t
  change Y.col b ∈ _
  apply mem_firstCols _ (cellMatrix_det y i)
  intro u h
  have hj := (before_count (mark_strict s i) b j).mp t.isLt
  rw [show (cellMatrix y i).adjugate *ᵥ Y.col b = ((cellMatrix y i).adjugate * X * B).col b
    by rw [Matrix.mul_assoc]; rfl]
  exact hz b u (le_trans (show prescribedPivots m (a i) b ≤ j.val from hj) h)

end ThreePlane.Pair
