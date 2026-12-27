module

public import ThreeGlobal.BranchSplitGraph

/-!
# Splitting a second stable packet in the marked chart

Choose arbitrary charts for both induced cuts. The relative graph
determines the remaining extension corner and recovers the second
packet, including its stabilizer.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix Module ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Affine
open Obstruction Block

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {t r s : VectorZ ι n} {ar : ι → Arrows n L}
    {P : Packet ι n L}

namespace PacketChart

variable (g : PacketChart K t) {X : g.Graphs L}
    (a : Chart K g.inside r) (x : a.Slot → L)
    (b : Chart K g.outside s) (y : b.Slot → L)

private theorem fixed_apply {m k : ℕ} (σ : L ≃ₐ[K] L)
    (M : Matrix (Fin m) (Fin k) L) (h : M.map σ = M) (x : Fin k → L) :
    M *ᵥ (σ ∘ x) = σ ∘ (M *ᵥ x) := by
  have e : σ ∘ (M *ᵥ x) = M.map σ *ᵥ (σ ∘ x) :=
    funext (σ.toAlgHom.toRingHom.map_mulVec M x)
  rwa [h,eq_comm] at e

theorem graph_fixed {F : VertexMaps (b.size true) (a.size false) L}
    (h : g.RelativeGraph a x b y X P F)
    (σ : L ≃ₐ[K] L) (hX : ∀ v, (X v).map σ = X v)
    (ha : ∀ i, σ (x i) = x i) (hb : ∀ i, σ (y i) = y i)
    (hf : ∀ v, (F v).map σ = F v) :
    ∀ v, conjugatePlane σ (P v) = P v := by
  intro v
  have p : (g.proj X v).map σ = g.proj X v := by
    rw [proj, ← submatrix_map, Matrix.map_mul, graphRows,fromCols_map,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_neg _ (map_neg _),hX,
      show ((g.gauge v).toChart L).map σ = _ from (g.gauge v).toChart_map σ.toAlgHom]
  have r : (g.pull L v).map σ = g.pull L v := by
    change (g.asBlock.retract (L := L) v).map σ = _
    rw [Block.Chart.retract,← submatrix_map,Matrix.map_mul,fromCols_map,
      Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_zero _ (map_zero _),
      show ((g.asBlock.gauge v).toChart L).map σ = _ from
        (g.asBlock.gauge v).toChart_map σ.toAlgHom]
    rfl
  have l : (a.project x v).map σ = a.project x v := by
    rw [Block.Chart.project,← submatrix_map,Matrix.map_mul,graphRows,fromCols_map,
      Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_neg _ (map_neg _),
      show (a.gr x v).map σ = a.gr x v from Matrix.ext fun i j => ha (.inl ⟨v,i,j⟩),
      show ((a.gauge v).toChart L).map σ = _ from (a.gauge v).toChart_map σ.toAlgHom]
  have i : (b.incl y v).map σ = b.incl y v := by
    rw [Block.Chart.incl,← submatrix_map,Matrix.map_mul,graphColumns,fromRows_map,
      Matrix.map_one _ (map_zero _) (map_one _),
      show (b.gr y v).map σ = b.gr y v from Matrix.ext fun i j => hb (.inl ⟨v,i,j⟩),
      show ((b.gauge v).ofChart L).map σ = _ from (b.gauge v).ofChart_map σ.toAlgHom]
  apply Submodule.eq_of_le_of_finrank_eq _ (conjugatePlane_finrank σ _)
  rintro _ ⟨z,hz,rfl⟩
  change σ ∘ z ∈ P v
  obtain ⟨w,e,q⟩ := (h v z).mp hz
  refine (h v _).mpr ⟨σ ∘ w,?_,?_⟩
  · rw [fixed_apply σ _ p, fixed_apply σ _ i,e]
  rw [fixed_apply σ _ r,fixed_apply σ _ l,fixed_apply σ _ (hf v),q]

/-- The induced graph determines the lower-left extension corner. -/
theorem split_exists (hx : preserved ar (g.packet X)) (hp : preserved ar P)
    (a : Chart K g.inside r) (x : a.Slot → L)
    (b : Chart K g.outside s) (y : b.Slot → L)
    (hM : a.outer x = g.restriction X ar)
    (hA : ∀ v, (a.gauge v).plane (a.gr x v) = g.insidePart X P v)
    (hN : b.outer y = g.quotient X ar)
    (hB : ∀ v, (b.gauge v).plane (b.gr y v) = g.outsidePart X P v) :
    ∃ F : VertexMaps (b.size true) (a.size false) L,
      (∀ e, a.project x (armTarget e) * g.extensionBlock X ar e * b.incl y (armSource e) =
        F (armTarget e) * b.family y true e - a.family x false e * F (armSource e)) ∧
      ∀ σ : L ≃ₐ[K] L, (∀ v, (X v).map σ = X v) →
        (∀ i, σ (x i) = x i) → (∀ i, σ (y i) = y i) →
        (∀ v, (F v).map σ = F v) → ∀ v, conjugatePlane σ (P v) = P v := by
  obtain ⟨F,h⟩ := g.graph_exists a x b y hA hB
  exact ⟨F,g.forced_corner a x b y hx hp hM hN hB h,g.graph_fixed a x b y h⟩

end PacketChart

end ThreePlane.Exchange
