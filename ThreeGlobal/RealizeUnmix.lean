module

public import ThreeGlobal.RealizeShort

/-!
# An independent cell presentation in any constant basis
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Cover Module Submodule

variable {K L ι : Type} [Field K] [Field L] [Algebra K L] {d r : ℕ}

def RationalMatrix (K : Type) [Field K] [Algebra K L] (g : Vector L d →ₗ[L] Vector L d) :=
  ∀ D : IntermediateField K L, ∀ v : Vector L d, (∀ i, v i ∈ D) → ∀ i, g v i ∈ D

def inBasis (g : Vector L d →ₗ[L] Vector L d) (x : Short L ι d r) : Short L ι d r :=
  fun u => g (col x u.1 u.2.1) u.2.2

theorem inBasis_field (g : Vector L d →ₗ[L] Vector L d) (h : RationalMatrix K g)
    (x : Short L ι d r) :
    IntermediateField.adjoin K (Set.range (inBasis g x)) ≤
      IntermediateField.adjoin K (Set.range x) := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨⟨i,j,a⟩,rfl⟩
  exact h _ (col x i j)
    (fun u => IntermediateField.subset_adjoin _ _ (Set.mem_range_self (i,j,u))) a

structure RationalBasis (K : Type) [Field K] [Algebra K L]
    (g : Vector L d ≃ₗ[L] Vector L d) : Prop where
  fwd : RationalMatrix K g.toLinearMap
  bwd : RationalMatrix K g.symm.toLinearMap

theorem RationalBasis.same {g : Vector L d ≃ₗ[L] Vector L d} (hg : RationalBasis K g)
    (x : Short L ι d r) :
    IntermediateField.adjoin K (Set.range (inBasis g.symm.toLinearMap x)) =
      IntermediateField.adjoin K (Set.range x) := by
  refine le_antisymm (inBasis_field _ hg.bwd x) ?_
  have h := inBasis_field _ hg.fwd (inBasis g.symm.toLinearMap x)
  have eq : inBasis g.toLinearMap (inBasis g.symm.toLinearMap x) = x := by
    funext ⟨i,j,a⟩
    exact congrFun (g.apply_symm_apply (col x i j)) a
  rwa [eq] at h

theorem shortMix_map (τ : L ≃ₐ[K] L) (hr : r ≤ d) (x : Short L ι d r) :
    shortMix hr (τ ∘ x) = τ ∘ shortMix hr x := by
  funext ⟨i,j,a⟩
  simp [shortMix,front,mixEntries,mix,lower,upper,fill,apply_ite τ,apply_dite τ]

theorem unmix [Finite ι] [IsAlgClosed L] {g : Vector L d ≃ₗ[L] Vector L d}
    (hg : RationalBasis K g) (hr : r ≤ d) {x : Short L ι d r}
    (hi : AlgebraicIndependent K x) :
    ∃ y : Short L ι d r, AlgebraicIndependent K y ∧
      IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range x) ∧
      ∀ i j, g (mix (fill y) i (Fin.castLE hr j)) = col x i j := by
  have other : AlgebraicIndependent K (inBasis g.symm.toLinearMap x) := by
    apply entries_independent_of_full_trdeg
    rw [hg.same]
    exact entries_trdeg_lower_bound (x := x) id hi
  obtain ⟨τ,hτ⟩ := match_parameters (shortMix_free hr hi) other
  let y := τ ∘ x
  have hy : AlgebraicIndependent K y := hi.map (f := τ.toAlgHom) τ.injective.injOn
  have eq : shortMix hr y = inBasis g.symm.toLinearMap x := (shortMix_map τ hr x).trans (funext hτ)
  refine ⟨y,hy,?_,fun i j => ?_⟩
  · rw [← shortMix_field hr hy,eq,hg.same]
  have a : mix (fill y) i (Fin.castLE hr j) = g.symm (col x i j) :=
    funext fun a => congrFun eq (i,j,a)
  rw [a,g.apply_symm_apply]

theorem unmix_flag (hr : r ≤ d) {g : Vector L d ≃ₗ[L] Vector L d}
    {x y : Short L ι d r} (hy : AlgebraicIndependent K y)
    (eq : ∀ i j, g (mix (fill y) i (Fin.castLE hr j)) = col x i j)
    (i : ι) {t : ℕ} (ht : t ≤ r) :
    columnFlag x i {j | j.val < t} = (flag (cellFrame (fill y) i) t).map g.toLinearMap := by
  have he : flag (cellFrame (fill y) i) t =
      flag (mixed (fill y) (fill_diagonal hy) i) t := by
    rw [flag_mixed,flag,step,cellFrame,basisOfColumns_coe]
  rw [he,flag,step,mixed,basisOfColumns_coe,map_span,Set.image_image,columnFlag]
  congr 1
  ext v
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨Fin.castLE hr j,hj,eq i j⟩
  rintro ⟨j,hj,rfl⟩
  exact ⟨⟨j.val,lt_of_lt_of_le hj ht⟩,hj,(eq i _).symm⟩

end ThreePlane.Exchange.Realize
