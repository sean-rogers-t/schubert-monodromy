module

public import ThreeGlobal.BranchArrowSignSecond
public import ThreeGlobal.BranchCoreAgree

/-!
# Rank comparison on the zero section of a pair chart
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Profile ThreePlane.Cover ThreePlane.Affine

namespace PacketChart
open Branch

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R]
    [Algebra K L] [Algebra K E] [Algebra K R] {n : ℕ}

open TrivSqZeroExt
variable {r : VectorZ ι n} (g : PacketChart K r)

theorem between_difference (U V : g.Graphs E) (v) :
    between V U v = g.splitProj V v - g.splitProj U v := by
  rw [between,Matrix.sub_mul,Matrix.one_mul,proj_absorb]

theorem difference_rank (U V : g.Graphs E) (v) :
    (between V U v).rank = (V v - U v).rank := by
  let i := g.gauge v
  let C := fromCols (0 : Matrix i.vertex.Cod i.vertex.Dom E)
    (1 : Matrix i.vertex.Cod i.vertex.Cod E)
  let D := fromCols (1 : Matrix i.vertex.Dom i.vertex.Dom E)
    (0 : Matrix i.vertex.Dom i.vertex.Cod E)
  let L := fromRows (0 : Matrix i.vertex.Dom i.vertex.Cod E)
    (1 : Matrix i.vertex.Cod i.vertex.Cod E)
  let A := fromRows (1 : Matrix i.vertex.Dom i.vertex.Dom E)
    (0 : Matrix i.vertex.Cod i.vertex.Dom E)
  let Z := V v - U v
  have h : graphColumns (V v) - graphColumns (U v) = L * Z := by
    rw [show L = _ from rfl, fromRows_mul, Matrix.zero_mul, Matrix.one_mul]
    ext s t
    cases s <;> simp [graphColumns, Z]
  have eq : between V U v = ((i.ofChart E * L) * Z) * (D * i.toChart E) := by
    rw [g.between_difference,splitProj,splitProj,← Matrix.sub_mul, ← Matrix.mul_sub, h,
      ← Matrix.mul_assoc _ L Z]
  have inL : C * i.toChart E * (i.ofChart E * L) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (i.toChart E),Gauge.to_of,Matrix.one_mul]
    simp [C,L,fromCols_mul_fromRows]
  have inR : D * i.toChart E * (i.ofChart E * A) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (i.toChart E),Gauge.to_of,Matrix.one_mul]
    simp [D,A,fromCols_mul_fromRows]
  have fact : Z = (C * i.toChart E) * between V U v * (i.ofChart E * A) := by
    rw [eq,← Matrix.mul_assoc (C * i.toChart E) _ (D * i.toChart E),
      ← Matrix.mul_assoc (C * i.toChart E) _ Z,inL,Matrix.one_mul,Matrix.mul_assoc Z,inR,
      Matrix.mul_one]
  apply le_antisymm
  · rw [eq]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  change Z.rank ≤ _
  rw [fact]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem zero_rank {i : Vertex} (x : Patch i E) (z : x.coordinates.Z = 0) :
    x.Y.rank = Fintype.card i.P := by
  have lo : Fintype.card i.P ≤ x.Y.rank := by
    have h : x.Y.toBlocks₁₁.rank = Fintype.card i.P :=
      rank_of_det_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp x.pivot).ne_zero
    exact h.ge.trans (rank_submatrix_le x.Y Sum.inl Sum.inl)
  refine le_antisymm ?_ lo
  have h : x.coordinates.diagonal =
      fromRows (1 : Matrix i.P i.P E) (0 : Matrix i.Q i.P E) *
      fromCols (1 : Matrix i.P i.P E) (0 : Matrix i.P i.H E) := by
    simp only [Coordinates.diagonal,z,fromRows_mul_fromCols,
      Matrix.one_mul,Matrix.zero_mul]
  have e := x.coordinates.factor
  rw [Patch.patch_coordinates] at e
  have ht : x.coordinates.diagonal.rank ≤ Fintype.card i.P := by
    rw [h]
    exact (rank_mul_le_left _ _).trans (rank_le_card_width _)
  conv_lhs => rw [e]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ht)

theorem pair_rank (p : Pairs g.diagram E) (hz : p.normal.zEntry = 0) (v) :
    rk (g.packetAt p true ⊔ g.packetAt p false) v =
      rk (g.packetAt p true) v + Fintype.card (g.diagram.vertex v).P := by
  have e := between_rank (g.point p false) (g.point p true) v
  rw [g.difference_rank, show g.point p false v - g.point p true v = (p.graph v).Y by
    change (p.graph v).X + _ - (p.graph v).X = _
    rw [add_sub_cancel_left], zero_rank (p.graph v) (Matrix.ext fun i j => congrFun hz ⟨v,i,j⟩)] at e
  rw [sup_comm,add_comm]
  exact (eq_sub_iff_add_eq.mp e).symm

theorem flat_of_zero (p : Pairs g.diagram R)
    (j : R →ₐ[K] L) (ρ : R →ₐ[K] E)
    (hc : Centered (p.map ρ.toRingHom)) (hz : j ∘ p.normal.zEntry = 0) :
    rk (g.packetAt (p.map j.toRingHom) true ⊔ g.packetAt (p.map j.toRingHom) false) =
      rk (g.packetAt (p.map ρ.toRingHom) true ⊔ g.packetAt (p.map ρ.toRingHom) false) := by
  have z : (p.map ρ.toRingHom).normal.zEntry = 0 :=
    funext fun t => congrFun (congrFun (Patch.z_eq_zero _ (hc t.1)) t.2.1) t.2.2
  have jz : (p.map j.toRingHom).normal.zEntry = 0 := by rw [normal_z_map]; exact hz
  funext v
  rw [g.pair_rank _ jz,g.pair_rank _ z]
  exact congrArg (· + _) (congrFun (static_rank (g.point p true) j ρ) v)

end PacketChart

end ThreePlane.Exchange
