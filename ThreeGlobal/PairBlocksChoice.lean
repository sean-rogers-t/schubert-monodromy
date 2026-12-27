module

public import ThreeGlobal.PairBlocksProjection
public import ThreeBridge.Adapt

/-!
# A centered graph chart at every split pair

First put the two frames into simultaneous graph form over the
constant field. Permuting each of the two index sets then places a
maximal nonzero minor of the graph difference in its leading block.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair

open Matrix ThreePlane.Affine

variable {L : Type} [Field L] {t h m : ℕ}

/-- Reindex the graph difference so its leading block is a unit of
the full rank, even if the two planes coincide. -/
theorem vertex_of_rank (Y : Matrix (Fin m) (Fin h) L) :
    ∃ (i : Vertex) (p : i.Dom ≃ Fin h) (q : i.Cod ≃ Fin m),
      IsUnit (Y.submatrix q p).toBlocks₁₁ ∧ (Y.submatrix q p).rank ≤ Fintype.card i.P := by
  classical
  obtain ⟨s,t,hu⟩ := ThreePlane.Bridge.pivot_of_rank (N := Y) rfl
  have hs : Function.Injective s := by
    intro a b hab
    by_contra hne
    exact hu (Matrix.det_zero_of_row_eq hne (funext fun c => by
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hab]))
  have ht : Function.Injective t := by
    intro a b hab
    by_contra hne
    exact hu (Matrix.det_zero_of_column_eq hne (fun c => by
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hab]))
  let i : Vertex := { P := Fin Y.rank, H := {x // x ∉ Set.range t}, Q := {x // x ∉ Set.range s} }
  let p : i.Dom ≃ Fin h :=
    (Equiv.sumCongr (Equiv.ofInjective t ht) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range t))
  let q : i.Cod ≃ Fin m :=
    (Equiv.sumCongr (Equiv.ofInjective s hs) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range s))
  refine ⟨i, p, q, ?_, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hu)
  · change _ ≤ Fintype.card (Fin Y.rank)
    rw [Fintype.card_fin]
    exact (Matrix.rank_submatrix Y q p).le

/-- Choose a single constant-field chart at a given ordered pair, with
a maximal pivot at the reference point. -/
theorem exists_gauge (K : Type) [Field K] [Infinite K] [Algebra K L]
    (H P : Submodule L (Fin t → L)) (hH : Good h H) (hP : Good h P) :
    ∃ g : Gauge K t h, Nonempty (g.At H P) := by
  obtain ⟨A,D,ha,rfl⟩ := hH
  obtain ⟨B,E,hb,rfl⟩ := hP
  have hh : h ≤ t := by
    have h' := (Matrix.rank_mul_le_right D A).trans (Matrix.rank_le_card_height A)
    rwa [ha, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at h'
  let e : Fin h ⊕ Fin (t - h) ≃ Fin t := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_of_le hh])
  obtain ⟨M,N,hm,hn,hA,hB⟩ := common_matrix K e A B D E ha hb
  have hn' : N.map (algebraMap K L) * M.map (algebraMap K L) = 1 := by
    rw [← Matrix.map_mul, hn, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨X,hX⟩ := exists_graph_frame _ _ hn' A hA
  obtain ⟨Z,hZ⟩ := exists_graph_frame _ _ hn' B hB
  obtain ⟨i,p,q,hpq,hr⟩ := vertex_of_rank (Z - X)
  let l := Equiv.sumCongr p q
  let g : Gauge K t h := {
    vertex := i
    size := (Fintype.card_congr p).trans (Fintype.card_fin _)
    front := M.submatrix l id
    back := N.submatrix id l
    fb := by
      rw [← Matrix.submatrix_mul M N l id l Function.bijective_id, hm, submatrix_one_equiv]
    bf := by
      rw [Matrix.submatrix_mul_equiv, hn, submatrix_id_id]
  }
  have hg (U : Matrix (Fin (t - h)) (Fin h) L) :
      g.plane (U.submatrix q p) = (N.map (algebraMap K L) * graphColumns U).mulVecLin.range := by
    have hc : graphColumns (U.submatrix q p) = (graphColumns U).submatrix l p := by
      ext j k
      cases j with
      | inl a => simp [graphColumns, l, Matrix.one_apply]
      | inr a => rfl
    change ((N.map (algebraMap K L)).submatrix id l * graphColumns _).mulVecLin.range = _
    rw [hc, Matrix.submatrix_mul_equiv, range_reindex]
  refine ⟨g, ⟨⟨⟨X.submatrix q p, (Z - X).submatrix q p, hpq⟩, (hg X).trans hX, ?_, hr⟩⟩⟩
  change g.plane ((X + (Z - X)).submatrix q p) = _
  rw [add_sub_cancel, hg, hZ]

end ThreePlane.Pair
