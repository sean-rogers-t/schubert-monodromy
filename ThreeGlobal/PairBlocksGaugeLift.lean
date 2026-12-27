module

public import ThreeGlobal.PairBlocksGaugePlane

/-!
# Lifting a pair in its chosen graph chart

The leading coordinate matrix is invertible after reduction. The
same is therefore true on every pointed local test. This argument
uses a split frame over the test ring itself.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix ThreePlane.Affine

variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    {t h : ℕ}

/-- Right multiplication by an invertible block leaves the plane unchanged. -/
theorem range_mul_unit {I J : Type} [Fintype J] [DecidableEq J] (X : Matrix I J A)
    {U : Matrix J J A} (hu : IsUnit U) :
    (X * U).mulVecLin.range = X.mulVecLin.range := by
  have hs : Function.Surjective U.mulVecLin := mulVec_surjective_iff_isUnit.mpr hu
  rw [mulVecLin_mul, LinearMap.range_comp, LinearMap.range_eq_top.mpr hs, ← LinearMap.range_eq_map]

/-- A left inverse for a coordinate system and an invertible leading block
put a given frame into graph form. -/
theorem exists_graph_frame {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq T] (M : Matrix (I ⊕ J) T A)
    (N : Matrix T (I ⊕ J) A) (hn : N * M = 1) (W : Matrix T I A)
    (hw : IsUnit (M * W).toRows₁) :
    ∃ X : Matrix J I A, (N * graphColumns X).mulVecLin.range = W.mulVecLin.range := by
  let V := M * W
  let U := V.toRows₁
  let X := V.toRows₂ * (↑hw.unit⁻¹ : Matrix I I A)
  have hu : graphColumns X * U = V := by
    rw [graphColumns, fromRows_mul, Matrix.one_mul]
    have hh : (↑hw.unit⁻¹ : Matrix I I A) * U = 1 := hw.unit.inv_mul
    unfold X
    rw [Matrix.mul_assoc, hh, Matrix.mul_one, fromRows_toRows]
  refine ⟨X, ?_⟩
  rw [← range_mul_unit _ hw, Matrix.mul_assoc]
  change (N * (graphColumns X * U)).mulVecLin.range = _
  rw [hu]
  unfold V
  rw [← Matrix.mul_assoc, hn, Matrix.one_mul]

namespace Gauge

variable (g : Gauge K t h)

/-- Use the leading minor to write a frame in graph form. -/
theorem exists_plane (W : Matrix (Fin t) g.vertex.Dom A)
    (hw : IsUnit (g.toChart A * W).toRows₁) :
    ∃ X : Matrix g.vertex.Cod g.vertex.Dom A, g.plane X = W.mulVecLin.range := by
  exact exists_graph_frame _ _ (g.of_to A) W hw

theorem exists_lift_plane (w : A →ₐ[K] L) [IsLocalHom w]
    (W : Submodule A (Fin t → A)) (hw : Good h W)
    (X : Matrix g.vertex.Cod g.vertex.Dom L) (hr : extend w.toRingHom W = g.plane X) :
    ∃ Y : Matrix g.vertex.Cod g.vertex.Dom A, g.plane Y = W ∧ Y.map w = X := by
  obtain ⟨M, _, _, rfl⟩ := hw
  let N := M.submatrix id (Fintype.equivFinOfCardEq g.size)
  have hn : N.mulVecLin.range = M.mulVecLin.range := range_reindex _ _
  have hN : (N.map w).mulVecLin.range = g.plane X := by
    rw [← hr, ← hn]
    exact range_map_mulVecLin _ w.toRingHom
  have hi : IsUnit (g.toChart L * N.map w).toRows₁ := by
    apply mulVec_surjective_iff_isUnit.mp
    intro v
    have hm : g.ofChart L *ᵥ ((graphColumns X) *ᵥ v) ∈ g.plane X :=
      (g.of_mem_iff _ _).mpr ⟨v,rfl⟩
    rw [← hN] at hm
    obtain ⟨z,hz⟩ := hm
    have he := congrArg (g.toChart L *ᵥ ·) hz
    rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, to_of, one_mulVec,
      graphColumns_apply] at he
    exact ⟨z, funext fun i => congrFun he (Sum.inl i)⟩
  have hi' : IsUnit (g.toChart A * N).toRows₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff w]
    change IsUnit (w.toRingHom (g.toChart A * N).toRows₁.det)
    rw [w.toRingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
    change IsUnit ((g.toChart A * N).map w).toRows₁
    rw [Matrix.map_mul, toChart_map]
    exact hi
  obtain ⟨Y,hY⟩ := g.exists_plane N hi'
  refine ⟨Y, hY.trans hn, g.plane_injective L ?_⟩
  rw [plane_map, hY, hn, hr]

variable {g} {H P : Submodule L (Fin t → L)}

/-- Every pair of lifts of the reference planes has a lift of the
reference patch, including the same invertible pivot. -/
theorem At.exists_lift (r : g.At H P) (w : A →ₐ[K] L) [IsLocalHom w]
    (H' P' : Submodule A (Fin t → A)) (hh : Good h H') (hp : Good h P')
    (hr : extend w.toRingHom H' = H) (pr : extend w.toRingHom P' = P) :
    ∃ q : Patch g.vertex A, q.map w.toRingHom = r.patch ∧
      g.plane q.X = H' ∧ g.plane (q.X + q.Y) = P' := by
  obtain ⟨X,hX,hX'⟩ := g.exists_lift_plane w H' hh _ (hr.trans r.left.symm)
  obtain ⟨U,hU,hU'⟩ := g.exists_lift_plane w P' hp _ (pr.trans r.right.symm)
  have he : (U - X).map w = r.patch.Y := by
    rw [Matrix.map_sub _ (map_sub w), hU', hX', add_sub_cancel_left]
  have ht : IsUnit (U - X).toBlocks₁₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff w]
    change IsUnit (w.toRingHom (U - X).toBlocks₁₁.det)
    rw [w.toRingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
    change IsUnit ((U - X).map w).toBlocks₁₁
    rw [he]
    exact r.patch.pivot
  refine ⟨⟨X, U - X, ht⟩, Patch.ext hX' he, hX, ?_⟩
  change g.plane (X + (U - X)) = P'
  rwa [add_sub_cancel]

end Gauge

end ThreePlane.Pair
