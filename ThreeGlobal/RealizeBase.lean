module

public import ThreeGlobal.RealizeChart

/-!
# The full parameter field after a change to triangular coordinates
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame MvPolynomial

variable {K F L ι κ J : Type} [Field K] [Field F] [Field L] [Algebra K L] [Algebra F L]
  {d q n : ℕ}

theorem fixed_adjoin (τ : L ≃ₐ[K] L) {x : J → L} (h : ∀ j, τ (x j) = x j)
    {z : L} (hz : z ∈ IntermediateField.adjoin K (Set.range x)) : τ z = z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    exact h j
  | algebraMap k => exact τ.commutes k
  | add _ _ _ _ p q => rw [map_add,p,q]
  | mul _ _ _ _ p q => rw [map_mul,p,q]
  | inv _ _ p => rw [map_inv₀,p]

theorem DefinesBase.change {x y : J → L} (base : DefinesBase K F x)
    (eq : IntermediateField.adjoin K (Set.range y) =
      IntermediateField.adjoin K (Set.range x)) : DefinesBase K F y := by
  intro τ
  rw [← base τ]
  refine ⟨fun h j => fixed_adjoin τ h ?_,fun h j => fixed_adjoin τ h ?_⟩
  · rw [eq]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
  rw [← eq]
  exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)

variable [Algebra (ParameterRing K ι κ d) F] [IsFractionRing (ParameterRing K ι κ d) F]

theorem parameter_free (hc : constants (genericMap (ParameterRing K ι κ d) F L) = algebraMap K L) :
    AlgebraicIndependent K (entriesAt (genericMap (ParameterRing K ι κ d) F L)) := by
  let w := genericMap (ParameterRing K ι κ d) F L
  have eq : (aeval (R := K) (entriesAt w)).toRingHom = w := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact (aeval_C _ _).trans (DFunLike.congr_fun hc.symm c)
    intro i
    exact aeval_X _ _
  exact algebraicIndependent_iff_injective_aeval.mpr (by
    change Function.Injective (aeval (R := K) (entriesAt w)).toRingHom
    rw [eq]
    exact genericMap_inj _ _ _)

theorem parameter_base (hc : constants (genericMap (ParameterRing K ι κ d) F L) = algebraMap K L) :
    DefinesBase K F (entriesAt (genericMap (ParameterRing K ι κ d) F L)) := by
  intro τ
  let R := ParameterRing K ι κ d
  let w := genericMap R F L
  constructor
  · intro h b
    have fixed : τ.toRingEquiv.toRingHom.comp w = w := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change τ (constants w c) = constants w c
        rw [show constants w = algebraMap K L from hc,τ.commutes]
      exact h
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective R b
    rw [map_div₀,map_div₀]
    exact congrArg₂ HDiv.hDiv (DFunLike.congr_fun fixed p) (DFunLike.congr_fun fixed q)
  exact fun h i => h (algebraMap R F (X i))

theorem inner_index (h : q+n ≤ d) (x : Short L ι d (q+n)) :
    ∃ u : ↥(strictIndices ι n) → Entry ι (Fin (q+n)) d,
      Function.Injective u ∧ innerCoordinates h x = x ∘ u := by
  let u : ↥(strictIndices ι n) → Entry ι (Fin (q+n)) d :=
    fun a => (a.val.1,mid (le_refl (q+n)) a.val.2.1,mid h a.val.2.2)
  refine ⟨u,?_,?_⟩
  · intro a b he
    have a₁ := congrArg Prod.fst he
    have a₂ := congrArg (fun u => u.2.1) he
    have a₃ := congrArg (fun u => u.2.2) he
    exact Subtype.ext (Prod.ext a₁ (Prod.ext (mid_inj (le_refl (q+n)) a₂) (mid_inj h a₃)))
  funext a
  unfold innerCoordinates innerEntries fill
  rw [dite_eq_left (show (mid h a.val.2.1).val < q+n from (mid (le_refl (q+n)) _).isLt)]
  rfl

end ThreePlane.Exchange.Realize
