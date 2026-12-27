module

public import ThreeGlobal.PairArmExists

/-!
# Split submodules and points of the unmarked Grassmannian

The subspace rank is k, whereas the Grassmannian used for descent
records the quotient rank m. This comparison is local on the source.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Pair
open Matrix Module ThreePlane.Bridge Schubert.Descent

variable {A : Type} [CommRing A] [IsLocalRing A] {n k m : ℕ}

theorem good_raw (hn : n = k + m) (P : Plane A (Fin n) (Fin 0) m) :
    Good k (Grass.raw P) := by
  obtain ⟨e,he⟩ := raw_framing hn P
  let f := e.toLinearMap.comp (LinearMap.inl A (Fin k → A) (Fin m → A))
  let d := (LinearMap.fst A (Fin k → A) (Fin m → A)).comp e.symm.toLinearMap
  refine ⟨f.toMatrix',d.toMatrix',?_,by rw [LinearMap.mulVecLin_toMatrix']; exact he⟩
  have hdf : d.comp f = LinearMap.id := LinearMap.ext fun x => by
    change (e.symm (e (x,0))).1 = x
    rw [e.symm_apply_apply]
  rw [← LinearMap.toMatrix'_comp, hdf, LinearMap.toMatrix'_id]

theorem Good.plane {H : Submodule A (Fin n → A)} (g : Good k H)
    (hn : n = k + m) : ∃ P : Plane A (Fin n) (Fin 0) m, Grass.raw P = H := by
  obtain ⟨X,D,hd,rfl⟩ := g
  let U := X.mulVecLin.range
  let r := X.mulVecLin.rangeRestrict.comp D.mulVecLin
  have hr : ∀ u : U, r u = u := fun u => Subtype.ext (range_proj hd u.property)
  have hc : IsCompl U r.ker := LinearMap.isCompl_of_proj hr
  obtain ⟨_,_⟩ := split_finite_free hc
  obtain ⟨_,_⟩ := split_finite_free hc.symm
  have hi : Function.Injective X.mulVecLin := fun u v h => by
    have hu := congrArg D.mulVec h
    simpa only [mulVecLin_apply, mulVec_mulVec, hd, one_mulVec] using hu
  have hu : finrank A U = k := (LinearMap.finrank_range_of_inj hi).trans
    (by rw [finrank_pi, Fintype.card_fin])
  have hv := (U.prodEquivOfIsCompl r.ker hc).finrank_eq
  rw [finrank_prod, hu, finrank_pi, Fintype.card_fin] at hv
  let p := LinearMap.fst A (Fin n → A) (Fin 0 → A)
  let f := U.mkQ.comp p
  have hf : Function.Surjective f := U.mkQ_surjective.comp (LinearMap.fst_surjective (R := A))
  let e := (f.quotKerEquivOfSurjective hf).trans (U.quotientEquivOfIsCompl r.ker hc)
  have hrank (z : PrimeSpectrum A) : rankAtStalk (R := A) (_ ⧸ f.ker) z = m := by
    rw [rankAtStalk_eq_of_equiv e, rankAtStalk_eq_finrank_of_free]
    exact Nat.add_left_cancel (hv.trans hn)
  refine ⟨⟨f.ker, Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm, hrank⟩,?_⟩
  change f.ker.map p = U
  unfold f
  rw [LinearMap.ker_comp, Submodule.ker_mkQ,
    Submodule.map_comap_eq_of_surjective (LinearMap.fst_surjective (R := A))]

end ThreePlane.Pair
