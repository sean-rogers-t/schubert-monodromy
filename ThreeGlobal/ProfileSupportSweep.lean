module

public import ThreeGlobal.ProfileSupportPlanes

/-!
# Vertex changes of basis and specialization of the template

The adjugate transports a source vector back up to a scalar. For
invertible bases that scalar can be absorbed into the sparse matrix,
so every admissible arrow in the new coordinates is attained.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Matrix ThreePlane.Pair MvPolynomial

variable {K L ι A B : Type} [Field K] [Field L] [CommRing A] [CommRing B]
    {n m k : ℕ} {h : ι → Fin (n+1) → ℕ} {d : ArmVertex ι n → ℕ}

theorem sweepMatrix_map (x : Vars ι n → A) (f : A →+* B) (b : ArmArrow ι n) :
    (sweepMatrix h k d x b).map f = sweepMatrix h k d (f ∘ x) b := by
  have hs : (sparseMatrix h k d x b).map f = sparseMatrix h k d (f ∘ x) b := by
    ext i j
    simp [sparseMatrix, apply_ite f]
  have ha : (vertexMatrix x (armSource b)).adjugate.map f =
      (vertexMatrix (f ∘ x) (armSource b)).adjugate := f.map_adjugate _
  rw [sweepMatrix, Matrix.map_mul, Matrix.map_mul, hs, ha]
  rfl

theorem map_template (f : MvPolynomial (Vars ι n) K →+* A) (t : Entry ι n) :
    f (template K h k d t) = sweepMatrix h k d (f ∘ X) t.1 t.2.1 t.2.2 := by
  rw [← sweepMatrix_map]
  rfl

theorem aeval_template [Algebra K A] (x : Vars ι n → A) (t : Entry ι n) :
    aeval (R := K) x (template K h k d t) = sweepMatrix h k d x t.1 t.2.1 t.2.2 := by
  let w := (aeval (R := K) x).toRingHom
  have he : w ∘ X = x := funext (aeval_X x)
  exact (map_template w t).trans (by rw [he])

/-- The same specialization sets every vertex matrix to the identity,
also at vertices of dimension zero. -/
theorem vertexMatrix_det_ne_zero (K : Type) [Field K] (v : ArmVertex ι n) :
    (vertexMatrix (X (R := K)) v).det ≠ 0 := by
  let y : Vars ι n → K := Sum.elim (fun t => if t.2.1 = t.2.2 then 1 else 0) (fun _ => 0)
  have he : (eval y).mapMatrix (vertexMatrix X v) = 1 := by
    ext r c
    change eval y (X (.inl ⟨v,r,c⟩)) = _
    rw [eval_X, Matrix.one_apply]
    rfl
  intro h
  have hh := congrArg (eval y) h
  rw [RingHom.map_det, he, Matrix.det_one, map_zero] at hh
  exact one_ne_zero hh

theorem carries_sweep (G : Matrix (Fin n) (Fin n) L) (F : Matrix (Fin m) (Fin m) L)
    {M : Matrix (Fin m) (Fin n) L} {U : Submodule L (Fin n → L)}
    {V : Submodule L (Fin m → L)} (hm : Carries M U V) :
    Carries (F * M * G.adjugate) (U.map G.mulVecLin) (V.map F.mulVecLin) := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_,hm _ (U.smul_mem G.det hx),?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec x G.adjugate G, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_mulVec]

def pullMatrix (g : GeneralLinearGroup (Fin n) L) (f : GeneralLinearGroup (Fin m) L)
    (M : Matrix (Fin m) (Fin n) L) : Matrix (Fin m) (Fin n) L :=
  g.val.det⁻¹ • ((f⁻¹).val * M * g.val)

theorem sweep_pull (g : GeneralLinearGroup (Fin n) L) (f : GeneralLinearGroup (Fin m) L)
    (M : Matrix (Fin m) (Fin n) L) :
    f.val * pullMatrix g f M * g.val.adjugate = M := by
  have hu := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
  rw [pullMatrix, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_adjugate,
    Matrix.mul_smul, Matrix.mul_one, inv_smul_smul₀ hu.ne_zero]

theorem carries_pull (g : GeneralLinearGroup (Fin n) L) (f : GeneralLinearGroup (Fin m) L)
    {M : Matrix (Fin m) (Fin n) L} {U : Submodule L (Fin n → L)}
    {V : Submodule L (Fin m → L)}
    (hm : Carries M (U.map g.val.mulVecLin) (V.map f.val.mulVecLin)) :
    Carries (pullMatrix g f M) U V := by
  intro x hx
  obtain ⟨y,hy,he⟩ := hm _ ⟨x,hx,rfl⟩
  change f.val *ᵥ y = M *ᵥ g.val *ᵥ x at he
  rw [pullMatrix, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← he, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  exact V.smul_mem _ hy

end ThreePlane.Profile
