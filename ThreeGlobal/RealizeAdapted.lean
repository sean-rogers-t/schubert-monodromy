module

public import ThreeGlobal.RealizeMiddle

/-!
# Projection in a basis adapted to the interval
-/

@[expose] public section
noncomputable section

namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame Module Submodule

variable {L ι : Type} [Field L] {d q n : ℕ}

structure Adapted (A M : Submodule L (Vector L d)) (h : q+n ≤ d)
    (g : Vector L d ≃ₗ[L] Vector L d) (z : Vector L n →ₗ[L] Vector L d) : Prop where
  inj : Function.Injective z
  range : z.range = M
  dis : Disjoint A M
  dim : finrank L A + (q+n) = d
  tail : ∀ v, g v ∈ A → ∀ i : Fin d, i.val < q+n → v i = 0
  head : ∀ v, g v ∈ A ⊔ M → ∀ i : Fin d, i.val < q → v i = 0
  middle : ∀ v, (∀ i : Fin d, i.val < q → v i = 0) → g v - z (v ∘ mid h) ∈ A

variable {A M : Submodule L (Vector L d)} {h : q+n ≤ d}
  {g : Vector L d ≃ₗ[L] Vector L d} {z : Vector L n →ₗ[L] Vector L d}

theorem map_dim (inj : Function.Injective z) (P : Submodule L (Vector L n)) :
    finrank L ↥(P.map z) = finrank L P := (equivMapOfInjective z inj P).finrank_eq.symm

theorem Adapted.residual_dim (a : Adapted A M h g z) : finrank L M = n := by
  rw [← a.range,LinearMap.range_eq_map,map_dim a.inj]
  simp

theorem adapt_disjoint (x : Values L ι (Fin d) d) (i : ι) {t : ℕ} (ht : t ≤ d)
    (zero : ∀ v, g v ∈ A → ∀ u : Fin d, u.val < t → v u = 0) :
    Disjoint A ((flag (cellFrame x i) t).map g.toLinearMap) := by
  apply disjoint_def.mpr
  rintro _ ha ⟨v,hv,rfl⟩
  rw [cell_prefix_zero x i ht hv (zero v ha),map_zero]

theorem Adapted.compl (a : Adapted A M h g z) (x : Values L ι (Fin d) d) (i : ι) :
    IsCompl (A ⊔ M) ((flag (cellFrame x i) q).map g.toLinearMap) := by
  have dis := adapt_disjoint x i (by omega) a.head
  refine ⟨dis,codisjoint_iff.mpr (eq_top_of_finrank_eq ?_)⟩
  rw [direct_dim dis,direct_dim a.dis,map_dim g.injective,flag_dim,
    min_eq_left (by omega),a.residual_dim,finrank_pi,Fintype.card_fin]
  have := a.dim
  omega

theorem Adapted.mid_column (a : Adapted A M h g z) (x : Values L ι (Fin d) d) (i : ι)
    (j : Fin n) :
    g (lower x i (mid h j)) - z (lower (innerEntries h x) i j) ∈ A := by
  have eq : lower (innerEntries h x) i j = lower x i (mid h j) ∘ mid h := by
    funext u
    simp [lower,innerEntries,mid,Fin.ext_iff]
  rw [eq]
  apply a.middle
  intro u hu
  have lt : u < mid h j := by change u.val < q+j.val; omega
  simp [lower,not_lt_of_ge lt.le,lt.ne']

theorem Adapted.project (a : Adapted A M h g z) (x : Values L ι (Fin d) d) (i : ι)
    {t : ℕ} (ht : t ≤ n) :
    interval A M ((flag (cellFrame x i) (q+t)).map g.toLinearMap) =
      (flag (cellFrame (innerEntries h x) i) t).map z := by
  symm
  apply eq_of_le_of_finrank_eq
  · apply le_inf
    · rw [flag,step,cellFrame,basisOfColumns_coe,map_span,Set.image_image]
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have mem : lower x i (mid h j) ∈ flag (cellFrame x i) (q+t) := by
        rw [flag,step,cellFrame,basisOfColumns_coe]
        exact subset_span ⟨mid h j,Nat.add_lt_add_left hj q,rfl⟩
      refine mem_sup.mpr ⟨_,A.neg_mem (a.mid_column x i j),_,⟨_,mem,rfl⟩,?_⟩
      change -(g _ - z _) + g _ = z _
      rw [neg_sub,sub_add_cancel]
    rw [← a.range,LinearMap.range_eq_map]
    exact map_mono le_top
  have good := (adapt_disjoint x i h a.tail).mono_right
    (map_mono (flag_mono _ (Nat.add_le_add_left ht q)))
  have hd (w : ℕ) (le : w ≤ d) :
      finrank L ↥((flag (cellFrame x i) w).map g.toLinearMap) = w := by
    rw [map_dim g.injective,flag_dim,min_eq_left le]
  rw [map_dim a.inj,flag_dim,min_eq_left ht]
  exact (interval_dim a.dis good (map_mono (flag_mono _ (by omega))) (a.compl x i)
    a.residual_dim (hd _ (by omega)) (hd _ (by omega))).symm

end ThreePlane.Exchange.Realize
