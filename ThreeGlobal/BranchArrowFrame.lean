module

public import ThreeGlobal.BranchArrowValuation
public import ThreeGlobal.PairBlocksGaugeLift
public import ThreeGlobal.PairBlocksChoice
public import ThreeGlobal.ProfilePosition

/-!
# Choosing a graph integral at the place

A maximal minor over the valuation ring normalizes a frame so that
all coordinates are integral at the chosen place. Its pivot rows
are the identity, so reduction retains the full rank.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

open Matrix ThreePlane.Pair ThreePlane.Affine

namespace Branch

variable {K L R F : Type} [Field K] [Field F] [Field L] [CommRing R]
  [Algebra F L] [Algebra K L] [Algebra K R] {m h : ℕ}

omit [Algebra K L] [Algebra K R] in
private theorem maximal_entry {I : Type} [Finite I] (j : R →+* L) (hc : Compares F j)
    (d : I → algebraicClosure F L) (hn : ∃ i, d i ≠ 0) :
    ∃ i, d i ≠ 0 ∧ ∀ k, ∃ z, j z = (d k : L) / (d i : L) := by
  classical
  let : LE I := ⟨fun a b => ∃ z, (d a : L) = j z * (d b : L)⟩
  have : IsTrans I (· ≤ ·) := by
    constructor
    rintro a b c ⟨z, hz⟩ ⟨w, hw⟩
    exact ⟨z * w, by rw [map_mul, mul_assoc, ← hw, ← hz]⟩
  obtain ⟨i, hi, hm⟩ := (Set.toFinite {i | d i ≠ 0}).exists_maximal hn
  have h : (d i : L) ≠ 0 := fun e => hi (Subtype.ext e)
  refine ⟨i, hi, fun k => ?_⟩
  by_cases hk : d k = 0
  · exact ⟨0, by rw [hk]; simp⟩
  have hk' : (d k : L) ≠ 0 := fun e => hk (Subtype.ext e)
  have ha : IsAlgebraic F ((d k : L) / (d i : L)) :=
    mem_algebraicClosure_iff.mp (d k / d i).property
  rcases hc _ ha with e | ⟨u, hu⟩
  · exact e
  rw [inv_div] at hu
  obtain ⟨z, hz⟩ := hm hk ⟨u, ((eq_div_iff hk').mp hu).symm⟩
  exact ⟨z, (eq_div_iff h).mpr hz.symm⟩

private theorem pivot (B : Matrix (Fin m) (Fin h) L) (hr : B.rank = h) :
    ∃ s : Fin h → Fin m, (B.submatrix s id).det ≠ 0 := by
  obtain ⟨s, t, ht⟩ := Bridge.pivot_of_rank hr
  have hf : Function.Injective t := by
    intro a b he
    by_contra hne
    apply ht
    exact Matrix.det_zero_of_column_eq hne (fun _ => by rw [submatrix_apply, submatrix_apply, he])
  let e := Equiv.ofBijective t (Finite.injective_iff_bijective.mp hf)
  have he := Matrix.det_permute' e (B.submatrix s id)
  refine ⟨s, fun hz => ht ?_⟩
  rw [hz, mul_zero] at he
  exact he

private theorem normalized_entry (B : Matrix (Fin m) (Fin h) L) (s : Fin h → Fin m)
    (hu : IsUnit (B.submatrix s id).det) (i : Fin m) (k : Fin h) :
    (B * (B.submatrix s id)⁻¹) i k =
      (B.submatrix (Function.update s k i) id).det / (B.submatrix s id).det := by
  let M := B.submatrix s id
  let C := B * M⁻¹
  have he : C.submatrix s id = 1 := by
    rw [show C = B * M⁻¹ from rfl, Matrix.submatrix_mul _ _ s id _ Function.bijective_id,
      submatrix_id_id]
    exact mul_nonsing_inv _ hu
  have hu' : C.submatrix (Function.update s k i) id =
      (1 : Matrix (Fin h) (Fin h) L).updateRow k (C i) := by
    rw [← he]
    ext a b
    simp only [updateRow_apply, submatrix_apply, Function.update_apply]
    split <;> rfl
  have hd : (C.submatrix (Function.update s k i) id).det = C i k := by
    rw [hu', ← cramer_transpose_apply, transpose_one, cramer_one]
    rfl
  have hC : C * M = B := by
    unfold C
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  apply (eq_div_iff hu.ne_zero).mpr
  have e := congrArg (fun X => (Matrix.submatrix X (Function.update s k i) id).det) hC
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id,
    Matrix.det_mul, hd] at e
  exact e

omit [Algebra K L] [Algebra K R] in
theorem normalized_frame (j : R →+* L) (hj : Function.Injective j) (hc : Compares F j)
    (B : Matrix (Fin m) (Fin h) L) (hr : B.rank = h)
    (ha : ∀ i k, IsAlgebraic F (B i k)) :
    ∃ V : Matrix (Fin m) (Fin h) R,
      Good h V.mulVecLin.range ∧ (V.map j).mulVecLin.range = B.mulVecLin.range := by
  let E := algebraicClosure F L
  let T : Matrix (Fin m) (Fin h) E := Matrix.of fun i k => ⟨B i k,
    mem_algebraicClosure_iff.mpr (ha i k)⟩
  let d := fun s : Fin h → Fin m => (T.submatrix s id).det
  have he (s : Fin h → Fin m) : (d s : L) = (B.submatrix s id).det :=
    E.val.map_det _
  obtain ⟨s, hs, hs'⟩ := maximal_entry j hc d (by
    obtain ⟨s, hs⟩ := pivot B hr
    exact ⟨s, fun hz => hs ((he s).symm.trans (congrArg Subtype.val hz))⟩)
  have hu : IsUnit (B.submatrix s id).det := isUnit_iff_ne_zero.mpr
    (fun hz => hs (Subtype.ext ((he s).trans hz)))
  choose v hv using fun i k => hs' (Function.update s k i)
  let V := Matrix.of v
  have hv' : V.map j = B * (B.submatrix s id)⁻¹ := by
    ext i k
    change j (v i k) = _
    rw [hv, he, he, normalized_entry B s hu]
  refine ⟨V, ?_, ?_⟩
  · let D := (1 : Matrix (Fin m) (Fin m) R).submatrix s id
    refine ⟨V, D, ?_, rfl⟩
    have hd : D * V = V.submatrix s id := by
      unfold D
      rw [← Matrix.one_mul V] -- normalize the selected rows
      rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id,
        Matrix.one_mul]
    rw [hd]
    apply Matrix.map_injective hj
    change (V.submatrix s id).map j = (1 : Matrix (Fin h) (Fin h) R).map j
    rw [← submatrix_map, hv', Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id, mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hv']
  apply range_mul_unit
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact isUnit_iff_ne_zero.mpr (inv_ne_zero hu.ne_zero)

variable {Ω : Type} [Field Ω] [Algebra K Ω] [Infinite K]
  [Algebra K F] [IsScalarTower K F L]

/-- Change a graph chart with algebraic entries to one with all graph
coordinates in the local ring. Both charts are over the constants. -/
theorem integral_graph (j : R →ₐ[K] L) (hj : Function.Injective j) (hc : Compares F j.toRingHom)
    (ρ : R →ₐ[K] Ω) [IsLocalHom ρ] (g : Gauge K m h)
    (X : Matrix g.vertex.Cod g.vertex.Dom L) (ha : ∀ i k, IsAlgebraic F (X i k)) :
    ∃ (u : Gauge K m h) (Z : Matrix u.vertex.Cod u.vertex.Dom R),
      u.plane (Z.map j) = g.plane X := by
  let E := algebraicClosure F L
  let Y : Matrix g.vertex.Cod g.vertex.Dom E := Matrix.of fun i k =>
    ⟨X i k, mem_algebraicClosure_iff.mpr (ha i k)⟩
  let e := (Fintype.equivFinOfCardEq g.size).symm
  let B : Matrix (Fin m) (Fin h) E := (g.ofChart E * graphColumns Y).submatrix id e
  let i := E.val.restrictScalars K
  have hB : (B.map i).mulVecLin.range = g.plane X := by
    rw [show B = _ from rfl, ← submatrix_map, range_reindex, Matrix.map_mul, Gauge.ofChart_map,
      graphColumns, fromRows_map, Matrix.map_one _ (map_zero _) (map_one _)]
    rfl
  have hr : (B.map i).rank = h := by
    rw [← Matrix.finrank_range_mulVecLin, hB]
    exact Profile.finrank_of_good (g.good X)
  obtain ⟨V, hV, eq⟩ := normalized_frame j.toRingHom hj hc (B.map i) hr
    (fun a b => mem_algebraicClosure_iff.mp (B a b).property)
  let W := Pair.extend ρ.toRingHom V.mulVecLin.range
  obtain ⟨u, ⟨p⟩⟩ := exists_gauge K W W (hV.extend _) (hV.extend _)
  obtain ⟨Z, hz, _⟩ := u.exists_lift_plane ρ _ hV p.patch.X p.left.symm
  refine ⟨u, Z, ?_⟩
  rw [u.plane_map, hz]
  exact (range_map_mulVecLin V j.toRingHom).symm.trans (eq.trans hB)

end Branch

end ThreePlane.Exchange
