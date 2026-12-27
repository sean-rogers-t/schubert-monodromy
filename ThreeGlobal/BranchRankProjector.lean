module

public import ThreeGlobal.BranchCoreNormalize
public import ThreeGlobal.BranchArrowSignLine

/-!
# The graph projector and the rank of its difference

The projection defined using the finite index reordering is exactly the
integral graph projector. Two projectors in the same chart give a
difference whose rank is the displacement, also after any field embedding.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile
open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame ThreePlane.Cover

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n m : ℕ} {r : VectorZ ι n}
    {ar : ι → Arrows n L} {a : ι → Arrows n E} {f : fixing K ar}
    {j : R →ₐ[K] L} {ρ : R →ₐ[K] E} {X : Fiber ar r}

theorem PacketChart.graphProjection_eq (g : PacketChart K r) (U : g.Graphs L) :
    g.graphProjection U = g.splitProj U := by
  funext v
  let A := (g.gauge v).toChart L
  have h : (fromCols (1 : Matrix (g.Dom v) (g.Dom v) L) (0 : Matrix (g.Dom v) (g.Cod v) L)) *
      A = A.submatrix Sum.inl id := by
    ext i k
    simp [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  rw [graphProjection,inc,graphRead,splitProj,h]
  have e := Matrix.submatrix_mul ((g.gauge v).ofChart L * graphColumns (U v))
    (A.submatrix Sum.inl id) id (g.inIndex v) id (g.inIndex v).bijective
  rw [submatrix_id_id] at e
  exact e.symm

namespace Branch

theorem rank_scale (M : Matrix (Fin m) (Fin m) L) {c : L} (hc : c ≠ 0) :
    (c • M).rank = M.rank := by
  have le (B : Matrix (Fin m) (Fin m) L) (t : L) : (t • B).rank ≤ B.rank := by
    simpa only [Matrix.smul_mul,Matrix.one_mul] using
      (rank_mul_le_right (t • (1 : Matrix (Fin m) (Fin m) L)) B)
  exact le_antisymm (le M c) (by simpa only [inv_smul_smul₀ hc] using le (c • M) c⁻¹)

theorem rank_embed (i : L →ₐ[K] E) (M : Matrix (Fin m) (Fin m) L) :
    (M.map i).rank = M.rank :=
  le_antisymm (split_rank M (AlgHom.id K L) i) (split_rank M i (AlgHom.id K L))

namespace Duo

theorem diff_rank (d : Duo f j ρ X) (v) :
    (((d.diff v).map j).rank : ℤ) = shift X.val (action K ar r f X).val v := by
  have e : d.diff v = PacketChart.between d.V d.U v := by
    rw [diff,PacketChart.between,Matrix.sub_mul,Matrix.one_mul,PacketChart.proj_absorb]
  rw [e,PacketChart.between_rank_map,d.first,d.second,shift_symm,shift_alt]
  rfl

theorem diff_rank_embed (d : Duo f j ρ X) (i : L →ₐ[K] E) (v) :
    (((d.diff v).map (i.comp j)).rank : ℤ) = shift X.val (action K ar r f X).val v := by
  change ((((d.diff v).map j).map i).rank : ℤ) = _
  rw [rank_embed,d.diff_rank]

end Duo
end Branch
end ThreePlane.Exchange
