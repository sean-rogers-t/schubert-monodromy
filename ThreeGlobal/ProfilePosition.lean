module

public import ThreeGlobal.ProfileLink

/-!
# Simultaneous changes of basis at a vertex

A basis for the intersection extends separately to bases of each plane.
Combining the extensions and a basis of the exterior complement gives a
normal form depending only on the three ranks.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Profile

open Module Matrix ThreePlane.Pair

variable {L ι : Type} [Field L] {k n r : ℕ}

theorem finrank_of_good {U : Submodule L (Fin n → L)} (h : Good k U) :
    finrank L U = k := by
  obtain ⟨X,D,hd,rfl⟩ := h
  have hi : Function.Injective X.mulVecLin := fun u v huv => by
    have hu := congrArg D.mulVec huv
    simpa only [mulVecLin_apply, mulVec_mulVec, hd, one_mulVec] using hu
  rw [LinearMap.finrank_range_of_inj hi, finrank_pi, Fintype.card_fin]

private theorem frame_range {U : Submodule L (Fin n → L)} (h : finrank L U = k) :
    ∃ f : (Fin k → L) →ₗ[L] (Fin n → L), f.range = U := by
  let e := (finBasisOfFinrankEq L U h).equivFun.symm
  exact ⟨U.subtype.comp e.toLinearMap, by
    rw [LinearMap.range_comp_of_range_eq_top _ e.range, Submodule.range_subtype]⟩

private theorem split_under {U V : Submodule L (Fin n → L)} (le : U ≤ V) :
    ∃ W : Submodule L (Fin n → L), U ⊔ W = V ∧ finrank L U + finrank L W = finrank L V := by
  obtain ⟨W,hd,he⟩ := IsModularLattice.exists_disjoint_and_sup_eq le
  refine ⟨W,he,?_⟩
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero, he]

private abbrev Model (L : Type) (n k r : ℕ) :=
  ((Fin r → L) × (Fin (k-r) → L)) × ((Fin (k-r) → L) × (Fin (n-(k+k-r)) → L))

private theorem normal_form {H P : Submodule L (Fin n → L)}
    (hh : finrank L H = k) (hp : finrank L P = k) (hr : finrank L ↥(H ⊓ P) = r) :
    ∃ e : Model L n k r ≃ₗ[L] (Fin n → L),
      (e.toLinearMap.comp (LinearMap.inl L _ _)).range = H ∧
      (e.toLinearMap.comp ((LinearMap.inl L _ _).prodMap (LinearMap.inl L _ _))).range = P := by
  obtain ⟨U,hu,du⟩ := split_under (inf_le_left : H ⊓ P ≤ H)
  obtain ⟨V,hv,dv⟩ := split_under (inf_le_right : H ⊓ P ≤ P)
  obtain ⟨W,hw⟩ := (H ⊔ P).exists_isCompl
  have dw := Submodule.finrank_add_eq_of_isCompl hw
  rw [finrank_pi, Fintype.card_fin] at dw
  have ds := Submodule.finrank_sup_add_finrank_inf_eq H P
  obtain ⟨A,ha⟩ := frame_range hr
  obtain ⟨B,hb⟩ := frame_range (show finrank L U = k-r by omega)
  obtain ⟨C,hc⟩ := frame_range (show finrank L V = k-r by omega)
  obtain ⟨D,hd⟩ := frame_range (show finrank L W = n-(k+k-r) by omega)
  let f : Model L n k r →ₗ[L] (Fin n → L) := (A.coprod B).coprod (C.coprod D)
  have hs : Function.Surjective f := by
    have hv' : H ⊔ V = H ⊔ P := by
      conv_rhs => rw [← hv, ← sup_assoc, sup_eq_left.mpr (inf_le_left : H ⊓ P ≤ H)]
    rw [← LinearMap.range_eq_top]
    unfold f
    rw [LinearMap.range_coprod, LinearMap.range_coprod, LinearMap.range_coprod,
      ha, hb, hc, hd, hu, ← sup_assoc, hv', hw.sup_eq_top]
  have hf : finrank L (Model L n k r) = finrank L (Fin n → L) := by
    simp only [Model, finrank_prod, finrank_pi, Fintype.card_fin]
    omega
  let e := LinearEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mpr hs, hs⟩
  refine ⟨e, ?_, ?_⟩
  · rw [show e.toLinearMap = (A.coprod B).coprod (C.coprod D) from rfl,
      LinearMap.coprod_inl, LinearMap.range_coprod, ha, hb, hu]
  · rw [show e.toLinearMap = (A.coprod B).coprod (C.coprod D) from rfl,
      LinearMap.coprod_comp_prodMap, LinearMap.coprod_inl, LinearMap.coprod_inl,
      LinearMap.range_coprod, ha, hc, hv]

/-- Transitivity on ordered pairs with the same plane and intersection dimensions. -/
theorem align_planes {H P H' P' : Submodule L (Fin n → L)}
    (hh : finrank L H = k) (hp : finrank L P = k)
    (hh' : finrank L H' = k) (hp' : finrank L P' = k)
    (hr : finrank L ↥(H ⊓ P) = finrank L ↥(H' ⊓ P')) :
    ∃ g : GeneralLinearGroup (Fin n) L,
      H.map g.val.mulVecLin = H' ∧ P.map g.val.mulVecLin = P' := by
  obtain ⟨e,he,pe⟩ := normal_form hh hp hr
  obtain ⟨d,hd,pd⟩ := normal_form hh' hp' rfl
  let f := e.symm.trans d
  obtain ⟨g,hg⟩ := GeneralLinearGroup.toLin.surjective
    (LinearMap.GeneralLinearGroup.ofLinearEquiv f)
  have h : g.val.mulVecLin.comp e.toLinearMap = d.toLinearMap := by
    rw [← GeneralLinearGroup.coe_toLin, hg]
    exact LinearMap.ext fun x => show d (e.symm (e x)) = d x by rw [e.symm_apply_apply]
  refine ⟨g,?_,?_⟩
  · rw [← he, ← LinearMap.range_comp, ← LinearMap.comp_assoc, h, hd]
  · rw [← pe, ← LinearMap.range_comp, ← LinearMap.comp_assoc, h, pd]

theorem aligned_of_code {h : ι → Fin (n+1) → ℕ} {z z' : ChainPair h k L}
    (a : code z = code z') : Aligned z z' :=
  fun v => align_planes (finrank_of_good (z.good_leftAt v)) (finrank_of_good (z.good_rightAt v))
    (finrank_of_good (z'.good_leftAt v)) (finrank_of_good (z'.good_rightAt v)) (congrFun a v)

theorem aligned_iff_code {h : ι → Fin (n+1) → ℕ} {z z' : ChainPair h k L} :
    Aligned z z' ↔ code z = code z' := by
  refine ⟨fun a => ?_, aligned_of_code⟩
  funext v
  obtain ⟨g,hl,hr⟩ := a v
  have hi : Function.Injective g.val.mulVecLin := mulVec_injective_of_isUnit g.isUnit
  unfold code
  rw [← hl, ← hr, ← Submodule.map_inf _ hi]
  exact (Submodule.equivMapOfInjective _ hi _).finrank_eq

end ThreePlane.Profile
