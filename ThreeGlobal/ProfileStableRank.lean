module

public import ThreeGlobal.ProfileStable

/-!
# Dimension of the simultaneous constraints on one arrow

The equations for two pairs of planes overlap exactly on the maps
from the common source to the quotient by the sum of the two targets.
Compatible projections split any matrix satisfying the common
constraint into the sum of two singly constrained matrices.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Module Matrix ThreePlane.Pair

variable {L : Type} [Field L] {a b : ℕ}

/-- A projection onto the first plane that also preserves the second. -/
private theorem compatible_projection (H P : Submodule L (Fin a → L)) :
    ∃ f : End L (Fin a → L), (∀ x, f x ∈ H) ∧
      (∀ x ∈ H, f x = x) ∧ ∀ x ∈ P, f x ∈ P := by
  obtain ⟨W,hw,he⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : H ⊓ P ≤ P)
  have hwp : W ≤ P := le_sup_right.trans_eq he
  have hd : Disjoint W H := Submodule.disjoint_def.mpr fun x hx hy =>
    Submodule.disjoint_def.mp hw x ⟨hy,hwp hx⟩ hx
  obtain ⟨U,hu,hc⟩ := hd.exists_isCompl
  refine ⟨H.projection U hc.symm, Submodule.projection_apply_mem hc.symm,
    fun _ hx => Submodule.projection_apply_of_mem_left hc.symm hx, ?_⟩
  intro x hx
  rw [← he] at hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, Submodule.projection_apply_of_mem_left hc.symm hy.1,
    Submodule.projection_apply_of_mem_right hc.symm (hu hz), add_zero]
  exact hy.2

/-- The sum of the two matrix spaces is cut out by the common equations. -/
theorem stable_sup (H P : Submodule L (Fin a → L)) (J Q : Submodule L (Fin b → L)) :
    stable H J ⊔ stable P Q = stable (H ⊓ P) (J ⊔ Q) := by
  apply le_antisymm
  · apply sup_le
    · exact fun _ hm x hx => (le_sup_left : J ≤ J ⊔ Q) (hm x hx.1)
    · exact fun _ hm x hx => (le_sup_right : Q ≤ J ⊔ Q) (hm x hx.2)
  intro M hm
  obtain ⟨p,hp,ph,pp⟩ := compatible_projection H P
  obtain ⟨q,hq,qj,qq⟩ := compatible_projection J Q
  let Y := ((LinearMap.id - q).comp (M.mulVecLin.comp p)).toMatrix'
  have hy (x : Fin a → L) : Y *ᵥ x = M *ᵥ (p x) - q (M *ᵥ (p x)) := by
    unfold Y
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  refine Submodule.mem_sup.mpr ⟨M - Y,?_,Y,?_,sub_add_cancel _ _⟩
  · intro x hx
    rw [Matrix.sub_mulVec, hy, ph x hx, sub_sub_cancel]
    exact hq _
  · intro x hx
    have hz : M *ᵥ (p x) ∈ J ⊔ Q := hm _ ⟨hp x,pp x hx⟩
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hz
    rw [hy, ← he, map_add, qj u hu, add_sub_add_left_eq_sub]
    exact Q.sub_mem hv (qq _ hv)

/-- Restriction to the source plane followed by passage to the target quotient. -/
private def constraintMap (H : Submodule L (Fin a → L)) (J : Submodule L (Fin b → L)) :
    Matrix (Fin b) (Fin a) L →ₗ[L] (H →ₗ[L] (Fin b → L) ⧸ J) where
  toFun M := (J.mkQ.comp M.mulVecLin).domRestrict H
  map_add' M N := LinearMap.ext fun v => by
    change J.mkQ ((M + N) *ᵥ v.val) = J.mkQ (M *ᵥ v.val) + J.mkQ (N *ᵥ v.val)
    rw [Matrix.add_mulVec, map_add]
  map_smul' c M := LinearMap.ext fun v => by
    change J.mkQ ((c • M) *ᵥ v.val) = c • J.mkQ (M *ᵥ v.val)
    rw [Matrix.smul_mulVec, map_smul]

private theorem constraintMap_ker (H : Submodule L (Fin a → L)) (J : Submodule L (Fin b → L)) :
    (constraintMap H J).ker = stable H J := by
  ext M
  rw [LinearMap.mem_ker]
  constructor
  · intro he x hx
    exact (Submodule.Quotient.mk_eq_zero J).mp (LinearMap.congr_fun he ⟨x,hx⟩)
  · intro hm
    exact LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero J).mpr (hm _ x.property)

private theorem constraintMap_surjective (H : Submodule L (Fin a → L))
    (J : Submodule L (Fin b → L)) : Function.Surjective (constraintMap H J) := by
  intro g
  obtain ⟨u,hu⟩ := g.exists_extend
  obtain ⟨s,hs⟩ := J.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr J.mkQ_surjective)
  refine ⟨(s.comp u).toMatrix', LinearMap.ext fun x => ?_⟩
  change J.mkQ ((s.comp u).toMatrix' *ᵥ x.val) = g x
  rw [LinearMap.toMatrix'_mulVec]
  exact (LinearMap.congr_fun hs (u x)).trans (LinearMap.congr_fun hu x)

/-- A single constraint eliminates one rectangle of entries. -/
theorem stable_rank (H : Submodule L (Fin a → L)) (J : Submodule L (Fin b → L)) :
    (↑(finrank L (stable H J)) : ℤ) =
      (a : ℤ) * b - (↑(finrank L H) : ℤ) * ((b : ℤ) - finrank L J) := by
  have h := (constraintMap H J).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (constraintMap_surjective H J), finrank_top,
    finrank_linearMap, constraintMap_ker, finrank_matrix, Fintype.card_fin, Fintype.card_fin,
    finrank_self, mul_one, Nat.mul_comm b a] at h
  have hq := J.finrank_quotient_add_finrank
  rw [finrank_pi,Fintype.card_fin] at hq
  have eq : (b : ℤ) - finrank L J = finrank L ((Fin b → L) ⧸ J) := by omega
  rw [eq, ← Int.natCast_mul, ← Int.natCast_mul]
  omega

/-- Add back the overlap when imposing both constraints. -/
theorem stable_inf_rank (H P : Submodule L (Fin a → L)) (J Q : Submodule L (Fin b → L)) :
    (↑(finrank L ↥(stable H J ⊓ stable P Q)) : ℤ) =
      (a : ℤ) * b - (↑(finrank L H) : ℤ) * ((b : ℤ) - finrank L J)
        - (↑(finrank L P) : ℤ) * ((b : ℤ) - finrank L Q)
        + (↑(finrank L ↥(H ⊓ P)) : ℤ) * ((b : ℤ) - finrank L ↥(J ⊔ Q)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (stable H J) (stable P Q)
  rw [stable_sup] at h
  have he := congrArg (fun t : ℕ => (t : ℤ)) h
  simp only [Nat.cast_add, stable_rank] at he
  omega

end ThreePlane.Profile
