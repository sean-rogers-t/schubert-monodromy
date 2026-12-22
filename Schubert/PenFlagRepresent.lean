module

public import Schubert.PenFlagRead
import Schubert.AdaptedSplit

@[expose] public section

/-! # Every flag admits adapted frames -/

noncomputable section
namespace Schubert.PenFlag
open FrameMap FrameInputs Intrinsic Module LinearMap

private theorem pair_frames {K W V : Type} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A M : Submodule K V} (sub : A ≤ M) (da : finrank K A = finrank K W)
    (dm : finrank K M = finrank K W + 2) :
    ∃ L : (K × K × W) →ₗ[K] V,
      Function.Injective L ∧ range (tail L) = A ∧ range L = M := by
  let e : W ≃ₗ[K] A := LinearEquiv.ofFinrankEq _ _ da.symm
  let f := (Submodule.inclusion sub).comp e.toLinearMap
  have inj : Function.Injective f := (Submodule.inclusion_injective sub).comp e.injective
  let g := GrassGraph.adapted f inj
  let q : (K × K) ≃ₗ[K] (Fin (finrank K M - finrank K W) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [finrank_prod,finrank_self,finrank_pi,Fintype.card_fin,dm]
      omega)
  let u := ((LinearEquiv.prodAssoc K K K W).symm.trans
    (LinearEquiv.prodComm K (K × K) W)).trans ((LinearEquiv.refl K W).prodCongr q)
  let h := u.trans g.symm
  let L := M.subtype.comp h.toLinearMap
  have ht : tail L = A.subtype.comp e.toLinearMap := by
    apply LinearMap.ext
    intro w
    have e₁ : h (0,0,w) = f w := by
      apply g.injective
      rw [show g (f w) = (w,0) from GrassGraph.adapted_apply _ _ _]
      change g (g.symm (w,q (0,0))) = _
      rw [LinearEquiv.apply_symm_apply]
      exact Prod.ext rfl (map_zero q)
    exact congrArg Subtype.val e₁
  refine ⟨L,M.subtype_injective.comp h.injective,?_,?_⟩
  · rw [ht,range_comp_of_range_eq_top _ (range_eq_top.mpr e.surjective),Submodule.range_subtype]
  · rw [show L = M.subtype.comp h.toLinearMap from rfl,
      range_comp_of_range_eq_top _ (range_eq_top.mpr h.surjective),Submodule.range_subtype]

variable {α β ι K : Type} [Field K] [Fintype β] {a : ι → ℕ} {i : ι}

/-- Every geometric flag, with arbitrary input planes at the other
indices, is represented by the coordinate tuples used for the pencils. -/
theorem flagOf_surjective [Fintype α] (P : Flag K α β a i) :
    ∃ (x v : TgtIdx α β a → K) (h : Adapted i x v), flagOf i x v h = P := by
  let W (j : ι) := Fin (Fintype.card β - a j) → K
  obtain ⟨L,inj,lo,hi⟩ := pair_frames (W:=W i) P.lt.le
    (by rw [P.dim_lo,finrank_pi,Fintype.card_fin])
    (by rw [P.dim_hi,finrank_pi,Fintype.card_fin])
  let e (j : {j // j ≠ i}) : (K × W j.val) ≃ₗ[K] P.fixed j :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [P.dim_fixed,finrank_prod,finrank_self,finrank_pi,Fintype.card_fin])
  let M (j) := (P.fixed j).subtype.comp (e j).toLinearMap
  obtain ⟨p,hp⟩ := read_surjective (a:=a) i (L,M)
  let x := p ∘ Sum.inl
  let v := p ∘ Sum.inr
  have hx : extended (a:=a) x v i = L := congrArg Prod.fst hp
  have hy (j : {j // j ≠ i}) : frame ((tEquiv (a:=a)).symm x) j.val = M j :=
    congrFun (congrArg Prod.snd hp) j
  have h : Adapted (a:=a) i x v := by
    refine ⟨hx.symm ▸ inj,fun j hj => ?_⟩
    rw [hy ⟨j,hj⟩]
    exact (P.fixed _).subtype_injective.comp (e _).injective
  refine ⟨x,v,h,Flag.ext ?_ ?_ ?_⟩
  · change range (tail (extended x v i)) = _
    rwa [hx]
  · change range (extended x v i) = _
    rwa [hx]
  · funext j
    change range (frame ((tEquiv (a:=a)).symm x) j.val) = _
    rw [hy]
    unfold M
    rw [range_comp_of_range_eq_top _ (range_eq_top.mpr (e j).surjective),Submodule.range_subtype]

end Schubert.PenFlag
