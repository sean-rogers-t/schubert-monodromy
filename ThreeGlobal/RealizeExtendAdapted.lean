module

public import ThreeGlobal.RealizeExtendLinear

/-!
# Base extension preserves an adapted decomposition
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open Module Submodule ThreePlane.Frame ThreePlane.Profile ThreePlane.Bridge

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {d n q : ℕ} {A M : Submodule K (Vector K d)}
  {g : Vector K d ≃ₗ[K] Vector K d} {z : Vector K n →ₗ[K] Vector K d}
  {h : q+n ≤ d}

theorem disjoint_over (dis : Disjoint A M) :
    Disjoint (planeOver (algebraMap K L) A) (planeOver (algebraMap K L) M) := by
  apply disjoint_iff.mpr
  have eq : planeOver (algebraMap K L) (A ⊓ M) =
      planeOver (algebraMap K L) A ⊓ planeOver (algebraMap K L) M :=
    image_inf (Algebra.ofId K L) _ _
  rw [← eq,disjoint_iff.mp dis]
  exact finrank_eq_zero.mp (by rw [planeOver_dim,finrank_bot])

theorem over_vanish (i : Fin d) (zero : ∀ v, g v ∈ A → v i = 0) :
    planeOver (algebraMap K L) A ≤
      ((LinearMap.proj i).comp (overEquiv L g).symm.toLinearMap).ker := by
  apply span_le.mpr
  rintro _ ⟨v,hv,rfl⟩
  change overMap L g.symm.toLinearMap (algebraMap K L ∘ v) i = 0
  rw [overMap_const,Function.comp_apply,LinearEquiv.coe_toLinearMap,
    zero (g.symm v) (by rw [g.apply_symm_apply]; exact hv),map_zero]

theorem over_middle (ad : Adapted A M h g z) (v : Vector L d)
    (hv : ∀ i : Fin d, i.val < q → v i = 0) :
    overEquiv L g v - overMap L z (v ∘ mid h) ∈ planeOver (algebraMap K L) A := by
  let f := overMap L g.toLinearMap - (overMap L z).comp (restrictVec (mid h))
  change f v ∈ _
  rw [← expansion v,map_sum]
  apply sum_mem
  intro i _
  by_cases lt : i.val < q
  · rw [hv i lt,zero_smul,map_zero]
    exact zero_mem _
  rw [map_smul]
  apply smul_mem
  let w : Vector K d := Pi.single i 1
  have hw : ∀ j : Fin d, j.val < q → w j = 0 := by
    intro j hj
    have ne : j ≠ i := by omega
    simp [w,ne]
  rw [← const_single K L]
  change overMap L g.toLinearMap (algebraMap K L ∘ w) -
    overMap L z (algebraMap K L ∘ (w ∘ mid h)) ∈ _
  rw [overMap_const,overMap_const]
  exact subset_span ⟨_,ad.middle w hw,funext fun j => map_sub (algebraMap K L) _ _⟩

theorem Adapted.over (ad : Adapted A M h g z) :
    Adapted (planeOver (algebraMap K L) A) (planeOver (algebraMap K L) M)
      h (overEquiv L g) (overMap L z) := by
  refine ⟨overMap_injective ad.inj,by rw [overMap_range ad.inj,ad.range],
    disjoint_over ad.dis,by rw [planeOver_dim,ad.dim],?_,?_,over_middle ad⟩
  · intro v hv i lt
    have p := over_vanish i (fun x hx => ad.tail x hx i lt) hv
    change (overEquiv L g).symm (overEquiv L g v) i = 0 at p
    rwa [LinearEquiv.symm_apply_apply] at p
  intro v hv i lt
  have van (B : Submodule K (Vector K d)) (le : B ≤ A ⊔ M) :=
    over_vanish (L := L) (A := B) (g := g) i (fun x hx => ad.head x (le hx) i lt)
  have p := sup_le (van A le_sup_left) (van M le_sup_right) hv
  change (overEquiv L g).symm (overEquiv L g v) i = 0 at p
  rwa [LinearEquiv.symm_apply_apply] at p

end ThreePlane.Exchange.Realize
