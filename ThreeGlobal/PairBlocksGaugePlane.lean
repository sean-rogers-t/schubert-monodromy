module

public import ThreeGlobal.PairBlocksGauge
public import ThreeGlobal.PairGood

/-!
# Split graph planes and their common arrow conditions
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix ThreePlane.Affine

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {t h u k : ℕ}

/-- A permutation of the column indices leaves the spanned submodule unchanged. -/
theorem range_reindex {I J H : Type} [Fintype J] [Fintype H]
    (X : Matrix I J A) (e : H ≃ J) :
    (X.submatrix id e).mulVecLin.range = X.mulVecLin.range := by
  rw [range_mulVecLin, range_mulVecLin, show (X.submatrix id e).col = X.col ∘ e from rfl,
    e.surjective.range_comp]

namespace Gauge

variable (g : Gauge K t h) (l : Gauge K u k)

theorem good (X : Matrix g.vertex.Cod g.vertex.Dom A) : Good h (g.plane X) := by
  let Z := g.ofChart A * graphColumns X
  let D := fromCols (1 : Matrix g.vertex.Dom g.vertex.Dom A)
    (0 : Matrix g.vertex.Dom g.vertex.Cod A) * g.toChart A
  have hd : D * Z = 1 := by
    unfold D Z
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (g.toChart A), to_of, Matrix.one_mul,
      graphColumns_split]
  let e := (Fintype.equivFinOfCardEq g.size).symm
  refine ⟨Z.submatrix id e, D.submatrix e id, ?_, range_reindex Z e⟩
  rw [← Matrix.submatrix_mul D Z e id e Function.bijective_id, hd, submatrix_one_equiv]

theorem plane_map (X : Matrix g.vertex.Cod g.vertex.Dom A) (f : A →ₐ[K] B) :
    g.plane (X.map f) = extend f.toRingHom (g.plane X) := by
  have he : graphColumns (X.map f) = (graphColumns X).map f := by
    ext i j
    cases i with
    | inl i => simp [graphColumns, Matrix.one_apply, apply_ite f]
    | inr i => rfl
  rw [plane, plane, he, ← ofChart_map g f, ← Matrix.map_mul]
  exact range_map_mulVecLin _ f.toRingHom

theorem mem_plane_iff (X : Matrix g.vertex.Cod g.vertex.Dom A) (v : Fin t → A) :
    v ∈ g.plane X ↔ g.toChart A *ᵥ v ∈ (graphPlane X).val := by
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨z, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, to_of,
      Matrix.one_mul]
  · rintro ⟨z,hz⟩
    refine ⟨z, ?_⟩
    rw [mulVecLin_apply] at hz
    rw [mulVecLin_apply, ← mulVec_mulVec, hz, mulVec_mulVec, of_to,
      one_mulVec]

theorem of_mem_iff (X : Matrix g.vertex.Cod g.vertex.Dom A) (v : g.vertex.Amb → A) :
    g.ofChart A *ᵥ v ∈ g.plane X ↔ v ∈ (graphPlane X).val := by
  rw [mem_plane_iff, mulVec_mulVec, to_of, one_mulVec]

theorem plane_injective (A : Type) [CommRing A] [Algebra K A] :
    Function.Injective (g.plane (A := A)) := by
  intro X Y he
  apply (graphPlaneEquiv g.vertex.Dom g.vertex.Cod A).injective
  apply Subtype.ext
  change (graphPlane X).val = (graphPlane Y).val
  ext v
  rw [← g.of_mem_iff, ← g.of_mem_iff, he]

theorem carries_iff (M : Matrix (Fin u) (Fin t) A)
    (X : Matrix g.vertex.Cod g.vertex.Dom A) (Y : Matrix l.vertex.Cod l.vertex.Dom A) :
    Carries M (g.plane X) (l.plane Y) ↔ GraphCarries (g.arrow l M) X Y := by
  constructor
  · intro hm v hv
    have h := (l.mem_plane_iff Y _).mp (hm _ ((g.of_mem_iff X v).mpr hv))
    rw [mulVec_mulVec, mulVec_mulVec] at h
    exact h
  · intro hm v hv
    have h := hm _ ((g.mem_plane_iff X v).mp hv)
    rw [mulVecLin_apply, arrow, mulVec_mulVec, Matrix.mul_assoc _ (g.ofChart A),
      of_to, Matrix.mul_one, ← mulVec_mulVec] at h
    exact (l.mem_plane_iff Y _).mpr h

end Gauge

end ThreePlane.Pair
