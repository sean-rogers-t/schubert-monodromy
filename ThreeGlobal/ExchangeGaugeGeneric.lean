module

public import ThreeGlobal.ExchangeGaugeMark

/-!
# Every constant graph chart contains a generic plane

A common full frame exists because its two pivot determinants are
nonzero polynomials. Consequently the pivot for a second chart does
not vanish identically on the first graph chart. This proof is also
valid for zero-dimensional subspaces and zero-dimensional quotients.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair.Gauge

open Matrix MvPolynomial ThreePlane.Affine

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {t h : ℕ} (g f : Gauge K t h)

private def cols (W : Matrix (Fin t) (Fin h) A) : Matrix (Fin t) g.vertex.Dom A :=
  W.submatrix id (Fintype.equivFinOfCardEq g.size)

private def pivot (W : Matrix (Fin t) (Fin h) A) : Matrix g.vertex.Dom g.vertex.Dom A :=
  (g.toChart A * g.cols W).toRows₁

private def basis (X : Matrix g.vertex.Cod g.vertex.Dom A) : Matrix (Fin t) (Fin h) A :=
  (g.ofChart A * graphColumns X).submatrix id (Fintype.equivFinOfCardEq g.size).symm

omit [Algebra K A] in
private theorem cols_range (W : Matrix (Fin t) (Fin h) A) :
    (g.cols W).mulVecLin.range = W.mulVecLin.range := range_reindex _ _

private theorem basis_range (X : Matrix g.vertex.Cod g.vertex.Dom A) :
    (g.basis X).mulVecLin.range = g.plane X := range_reindex _ _

private theorem pivot_map (W : Matrix (Fin t) (Fin h) A) (e : A →ₐ[K] B) :
    e (g.pivot W).det = (g.pivot (W.map e)).det := by
  have z : (g.pivot W).map e = g.pivot (W.map e) := by
    have p : (g.toChart A * g.cols W).map e = g.toChart B * g.cols (W.map e) := by
      rw [Matrix.map_mul,toChart_map]
      rfl
    exact congrArg Matrix.toRows₁ p
  exact (e.toRingHom.map_det _).trans (congrArg Matrix.det z)

private theorem basis_map (X : Matrix g.vertex.Cod g.vertex.Dom A) (e : A →ₐ[K] B) :
    (g.basis X).map e = g.basis (X.map e) := by
  rw [basis,← submatrix_map,Matrix.map_mul,ofChart_map,graphColumns,
    fromRows_map,Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

private theorem pivot_unit (X : Matrix g.vertex.Cod g.vertex.Dom L)
    (W : Matrix (Fin t) (Fin h) L) (eq : W.mulVecLin.range = g.plane X) :
    IsUnit (g.pivot W) := by
  apply mulVec_surjective_iff_isUnit.mp
  intro v
  have hm : g.ofChart L *ᵥ ((graphColumns X) *ᵥ v) ∈ g.plane X :=
    (g.of_mem_iff _ _).mpr ⟨v,rfl⟩
  rw [← eq,← g.cols_range] at hm
  obtain ⟨z,hz⟩ := hm
  have he := congrArg (g.toChart L *ᵥ ·) hz
  rw [mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,to_of,one_mulVec,graphColumns_apply] at he
  exact ⟨z,funext fun i => congrFun he (Sum.inl i)⟩

private theorem of_pivot (W : Matrix (Fin t) (Fin h) L) (hu : IsUnit (g.pivot W)) :
    ∃ X : Matrix g.vertex.Cod g.vertex.Dom L, g.plane X = W.mulVecLin.range := by
  rw [← g.cols_range W]
  exact g.exists_plane _ hu

private theorem common_frame [Infinite K] :
    ∃ W : Matrix (Fin t) (Fin h) K, IsUnit (g.pivot W) ∧ IsUnit (f.pivot W) := by
  let R := MvPolynomial (Fin t × Fin h) K
  let M := Matrix.mvPolynomialX (Fin t) (Fin h) K
  let e (W : Matrix (Fin t) (Fin h) K) : R →ₐ[K] K :=
    aeval fun i : Fin t × Fin h => W i.1 i.2
  have eq (W) : M.map (e W) = W := Matrix.ext fun i j => aeval_X _ (i,j)
  have ev (a : Gauge K t h) (W) : e W (a.pivot M).det = (a.pivot W).det := by
    rw [pivot_map,eq]
  have nz (a : Gauge K t h) : (a.pivot M).det ≠ 0 := by
    let X := (0 : Matrix a.vertex.Cod a.vertex.Dom K)
    have u := Matrix.isUnit_iff_isUnit_det _ |>.mp
      (a.pivot_unit X (a.basis X) (a.basis_range X))
    intro h
    exact u.ne_zero (by rw [← ev,h,map_zero])
  have ex : ∃ W, e W ((g.pivot M).det * (f.pivot M).det) ≠ 0 := by
    by_contra! bad
    apply mul_ne_zero (nz g) (nz f)
    apply MvPolynomial.funext
    intro z
    rw [map_zero]
    exact bad (Matrix.of fun i j => z (i,j))
  obtain ⟨W,hw⟩ := ex
  rw [map_mul,ev,ev,mul_ne_zero_iff] at hw
  exact ⟨W,(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw.1),
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw.2)⟩

theorem reframe_of_free [Infinite K] {X : Matrix g.vertex.Cod g.vertex.Dom L}
    (hx : AlgebraicIndependent K (fun i : g.vertex.Cod × g.vertex.Dom => X i.1 i.2)) :
    ∃ Y : Matrix f.vertex.Cod f.vertex.Dom L, f.plane Y = g.plane X := by
  obtain ⟨W,u,v⟩ := g.common_frame f
  obtain ⟨X₀,h₀⟩ := g.of_pivot W u
  obtain ⟨Y₀,h₁⟩ := f.of_pivot W v
  have hu := f.pivot_unit Y₀ (g.basis X₀) ((g.basis_range X₀).trans (h₀.trans h₁.symm))
  let M := Matrix.mvPolynomialX g.vertex.Cod g.vertex.Dom K
  have ev (E : Type) [Field E] [Algebra K E] (U : Matrix g.vertex.Cod g.vertex.Dom E) :
      aeval (fun i : g.vertex.Cod × g.vertex.Dom => U i.1 i.2) (f.pivot (g.basis M)).det =
      (f.pivot (g.basis U)).det := by
    rw [pivot_map,basis_map]
    have hu : M.map (aeval (R := K) (fun i : g.vertex.Cod × g.vertex.Dom => U i.1 i.2)) = U :=
      Matrix.ext fun i j => aeval_X _ (i,j)
    rw [hu]
  rw [← g.basis_range X]
  apply f.of_pivot
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← ev]
  intro bad
  have z := algebraicIndependent_iff.mp hx _ bad
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero (by rw [← ev,z,map_zero])

end ThreePlane.Pair.Gauge
