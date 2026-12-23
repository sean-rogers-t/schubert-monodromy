module

public import ThreeBridge.PackedFrame

/-!
# A Grassmannian point from an ambient frame

Projection onto the final m coordinates in the frame exhibits a free
quotient. This works over every commutative parameter ring.
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Bridge

open Module Matrix Schubert.Descent

variable {D : Type*} [CommRing D] {k m n : ℕ}

theorem front_plane (hn : n = k + m) (hk : k ≤ n)
    {T : Matrix (Fin n) (Fin n) D} (ht : IsUnit T) :
    ∃ P : Plane D (Fin n) (Fin 0) m, (frontCols hk T).mulVecLin.range = Grass.raw P := by
  let t := T.toLinearEquiv' ht.invertible
  let e := t.symm.trans (frameSplit D hn)
  let q := (LinearMap.snd D (Fin k → D) (Fin m → D)).comp e.toLinearMap
  let p := LinearMap.fst D (Fin n → D) (Fin 0 → D)
  let f := q.comp p
  have hf : Function.Surjective f :=
    ((LinearMap.snd_surjective (R := D)).comp e.surjective).comp (LinearMap.fst_surjective (R := D))
  let d := f.quotKerEquivOfSurjective hf
  have hr (z : PrimeSpectrum D) : rankAtStalk (R := D) (_ ⧸ f.ker) z = m := by
    let _ := z.nontrivial
    rw [rankAtStalk_eq_of_equiv d, rankAtStalk_eq_finrank_of_free,
      finrank_pi, Fintype.card_fin]
    rfl
  refine ⟨⟨f.ker, Module.Finite.equiv d.symm, Module.Projective.of_equiv d.symm, hr⟩,?_⟩
  change _ = f.ker.map p
  unfold f
  rw [LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective (LinearMap.fst_surjective (R := D))]
  have he (x : Fin k → D) : e ((frontCols hk T).mulVecLin x) = (x,0) := by
    rw [← mul_frontMatrix, Matrix.mulVecLin_mul]
    change frameSplit D hn (t.symm (t ((frontMatrix D hk).mulVecLin x))) = _
    rw [t.symm_apply_apply]
    exact LinearMap.congr_fun (frameSplit_front D hn hk) x
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨u,rfl⟩
    change (e _).2 = 0
    rw [he]
  · intro hx
    refine ⟨(e x).1,e.injective ?_⟩
    rw [he]
    exact Prod.ext rfl hx.symm

end ThreePlane.Bridge

