module

public import ThreeGlobal.BranchCorePivot

/-!
# Rank and first-order comparison of two integral graph projectors
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange

open Module Matrix ThreePlane.Pair ThreePlane.Profile

open ThreePlane.Bridge ThreePlane.Affine ThreePlane.Frame

namespace PacketChart

variable {K L E R ι : Type} [Field K] [Field L] [Field E] [CommRing R] [Algebra K R]
    [Algebra K L] [Algebra K E] {n : ℕ} {r t : VectorZ ι n}
    {g : PacketChart K r} {h : PacketChart K t}


open Branch

def between (U : g.Graphs R) (V : h.Graphs R) (v) :=
  (1-h.splitProj V v) * g.splitProj U v

theorem between_map (U : g.Graphs R) (V : h.Graphs R) (j : R →ₐ[K] L) (v) :
    (between U V v).map j = between (fun w => (U w).map j) (fun w => (V w).map j) v := by
  rw [between,between,Matrix.map_mul,Matrix.map_sub _ (map_sub j),
    Matrix.map_one _ (map_zero _) (map_one _),proj_map,proj_map]

theorem between_rank (U : g.Graphs L) (V : h.Graphs L) (v) :
    ((between U V v).rank : ℤ) = rk (g.packet U ⊔ h.packet V) v - rk (h.packet V) v := by
  let X := g.packet U v
  let Y := h.packet V v
  let P := g.splitProj U v
  let Q := h.splitProj V v
  have p : P.mulVecLin.range = X := le_antisymm
    (by rintro _ ⟨x,rfl⟩; exact proj_mem U v x) (fun x hx => ⟨x,proj_fix U v x hx⟩)
  have q : (1-Q).mulVecLin.ker = Y := by
    ext x
    rw [LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,one_mulVec,sub_eq_zero]
    exact ⟨fun e => e.symm ▸ proj_mem V v x, fun hx => (proj_fix V v x hx).symm⟩
  change (((1-Q)*P).rank : ℤ) = (finrank L ↥(X ⊔ Y) : ℤ) - finrank L Y
  rw [← finrank_range_mulVecLin,mulVecLin_mul,LinearMap.range_comp,p]
  have d := dim_image (1-Q).mulVecLin X ⊥
  rw [Submodule.comap_bot,q,bot_sup_eq,finrank_bot,Nat.cast_zero,sub_zero] at d
  have := Submodule.finrank_sup_add_finrank_inf_eq X Y
  omega

theorem between_rank_map (U : g.Graphs R) (V : h.Graphs R) (j : R →ₐ[K] L) (v) :
    (((between U V v).map j).rank : ℤ) =
      rk (g.evalAt U j ⊔ h.evalAt V j) v - rk (h.evalAt V j) v := by
  rw [between_map,between_rank]

theorem static_rank (U : g.Graphs R) (j : R →ₐ[K] L) (ρ : R →ₐ[K] E) :
    rk (g.evalAt U j) = rk (g.evalAt U ρ) := by
  funext v
  let X := fun w => (U w).map j
  let Y := fun w => (U w).map ρ
  change (finrank L ↥(g.packet X v) : ℤ) = finrank E ↥(g.packet Y v)
  rw [← g.inc_range X v,← g.inc_range Y v,LinearMap.finrank_range_of_inj (g.inc_injective X v),
    LinearMap.finrank_range_of_inj (g.inc_injective Y v),finrank_pi,finrank_pi]

theorem sum_decreases (U : g.Graphs R) (V : h.Graphs R)
    (j : R →ₐ[K] L) (ρ : R →ₐ[K] E) [IsLocalHom ρ] :
    rk (g.evalAt U ρ ⊔ h.evalAt V ρ) ≤ rk (g.evalAt U j ⊔ h.evalAt V j) := by
  intro v
  have a := Int.ofNat_le.mpr (split_rank (between U V v) j ρ)
  rw [between_rank_map,between_rank_map,static_rank V j ρ] at a
  exact (sub_le_sub_iff_right _).mp a

theorem flat_at (U : g.Graphs R) (V : h.Graphs R)
    (j : R →ₐ[K] L) (ρ : R →ₐ[K] E) (v)
    (flat : rk (g.evalAt U j ⊔ h.evalAt V j) = rk (g.evalAt U ρ ⊔ h.evalAt V ρ)) :
    ((between U V v).map j).rank = ((between U V v).map ρ).rank := by
  apply Int.ofNat_inj.mp
  rw [between_rank_map,between_rank_map,flat, static_rank V j ρ]

end PacketChart

end ThreePlane.Exchange
