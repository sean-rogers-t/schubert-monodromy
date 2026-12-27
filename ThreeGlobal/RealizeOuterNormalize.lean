module

public import ThreeGlobal.RealizeOuterFlag

/-!
# Normalizing the common summand and reading the permutation of letters
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize.Spread

open ThreePlane.Frame Equiv Letters Matrix

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n N : ℕ}

theorem normalized_Z {w : Aux n N → L} (hw : AlgebraicIndependent K w) :
    ∃ b : Vector L n →ₗ[L] Vector L (n+(N+N)), Function.Injective b ∧
      b.range = (Z w).mulVecLin.range ∧ ∀ v i, b v (Fin.castAdd (N+N) i) = v i := by
  let A : Mat L n n := (Z w).submatrix (Fin.castAdd (N+N)) id
  have unit : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    apply det_ne (K := K)
    let f : Fin n × Fin n → Aux n N :=
      fun e => .inl (Fin.castAdd (N+N) e.1,Fin.castAdd (N+N) e.2)
    have inj : Function.Injective f := by
      intro i j h
      have eq := Sum.inl_injective h
      exact Prod.ext (Fin.castAdd_injective _ _ (congrArg Prod.fst eq))
        (Fin.castAdd_injective _ _ (congrArg Prod.snd eq))
    exact hw.comp f inj
  let b := (Z w).mulVecLin.comp A⁻¹.mulVecLin
  have hb (v) (i) : b v (Fin.castAdd (N+N) i) = v i := by
    change (A *ᵥ A⁻¹ *ᵥ v) i = v i
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A unit,Matrix.one_mulVec]
  refine ⟨b,?_,?_,hb⟩
  · intro u v h
    funext i
    rw [← hb u i,← hb v i,h]
  apply LinearMap.range_comp_of_range_eq_top
  apply LinearMap.range_eq_top.mpr
  intro x
  refine ⟨A *ᵥ x,?_⟩
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A unit,Matrix.one_mulVec]

theorem induced_letters {G : Fin 4 → Space L n N}
    {p : ∀ j, j ≤ N → Subsets (Fin N) j → Space L n N}
    (surj : ∀ j hj T, Outside G j T ↔ ∃ S, p j hj S = T)
    (inc : ∀ j hj k hk S T, p j hj S ≤ p k hk T ↔ S.val ⊆ T.val)
    (hn : 1 ≤ N) (τ : L ≃ₐ[K] L) (fix : ∀ i, conjugatePlane τ (G i) = G i) :
    ∃ σ : Equiv.Perm (Fin N), ∀ j hj S,
      conjugatePlane τ (p j hj S) = p j hj (subsetAction (Fin N) j σ S) := by
  have map (j) (hj) (S) : ∃ T, p j hj T = conjugatePlane τ (p j hj S) := by
    have h := (surj j hj _).mpr ⟨S,rfl⟩
    apply (surj j hj _).mp
    have el : conjugatePlane τ (large G) = large G := by
      unfold large
      rw [show conjugatePlane τ (G 0 ⊔ G 1) =
        conjugatePlane τ (G 0) ⊔ conjugatePlane τ (G 1) from Submodule.map_sup _ _ _,fix,fix]
    refine ⟨(show conjugatePlane τ (p j hj S) ≤ conjugatePlane τ (large G)
      from Submodule.map_mono h.le).trans_eq el,(conjugatePlane_finrank _ _).trans h.dim,fun i => ?_⟩
    rw [← fix i,← conjugatePlane_inf,conjugatePlane_finrank]
    exact h.meets i
  choose m hm using map
  have le (U V : Space L n N) :
      conjugatePlane τ U ≤ conjugatePlane τ V ↔ U ≤ V := by
    refine ⟨fun h => ?_,fun h => Submodule.map_mono h⟩
    have a : conjugatePlane τ⁻¹ (conjugatePlane τ U) ≤
        conjugatePlane τ⁻¹ (conjugatePlane τ V) := Submodule.map_mono h
    rwa [← conjugatePlane_mul,← conjugatePlane_mul,inv_mul_cancel,conjugatePlane_one,
      conjugatePlane_one] at a
  let s : Fin N → Subsets (Fin N) 1 := fun i => ⟨{i},Finset.card_singleton i⟩
  choose f hf using fun i => Finset.card_eq_one.mp (m 1 hn (s i)).property
  have mem (j) (hj) (S) (i) : f i ∈ (m j hj S).val ↔ i ∈ S.val := by
    rw [← Finset.singleton_subset_iff,← hf,← inc 1 hn j hj,hm,hm,le,inc]
    exact Finset.singleton_subset_iff
  have inj : Function.Injective f := by
    intro a b h
    apply Finset.mem_singleton.mp
    apply (mem 1 hn (s b) a).mp
    rw [h,hf]
    exact Finset.mem_singleton_self _
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨σ,fun j hj S => ?_⟩
  rw [← hm]
  apply congrArg (p j hj)
  apply Subtype.ext
  apply Finset.ext
  intro i
  obtain ⟨a,rfl⟩ := σ.surjective i
  rw [subsetAction_apply,mem_subsetPerm,σ.symm_apply_apply]
  exact mem j hj S a

end ThreePlane.Exchange.Realize.Spread
