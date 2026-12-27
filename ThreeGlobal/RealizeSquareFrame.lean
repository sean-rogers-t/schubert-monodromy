module

public import ThreeGlobal.RealizeOuterFlag
public import ThreeGlobal.RealizeBundle

/-!
# Reading a square array as a generic flag action

The upper triangular part remains independent of all flag coordinates.
This allows other parameter families to be held fixed while lifting.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Realize

open ThreePlane.Frame ThreePlane.Profile ThreePlane.Place ThreePlane.Bridge MvPolynomial

variable {K L E ι : Type} [Field K] [Field L] [Field E] [Algebra K L]
  {d n k m : ℕ}

open ThreePlane.Cover Spread

variable {J : Type} {a : ι → Fin k → ℕ} {x : Short L ι n n}

def Fixes {J : Type} (τ : L ≃ₐ[K] L) (x : J → L) : Prop := ∀ i, τ (x i) = x i

theorem Fixes.comp {I : Type} {y : J → L} {τ : L ≃ₐ[K] L}
    (h : Fixes τ y) (u : I → J) : Fixes τ (y ∘ u) := fun i => h (u i)

theorem Fixes.sum {I : Type} {y : J → L} {z : I → L} {τ : L ≃ₐ[K] L}
    (h : Fixes τ y) (h' : Fixes τ z) : Fixes τ (Sum.elim y z) := by
  rintro (i|i)
  · exact h i
  exact h' i

theorem substitute {I : Type} [Finite I] [Finite J] {x y : I → L} {t : J → L}
    (hi : AlgebraicIndependent K (Sum.elim x t))
    (field : IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range x)) :
    AlgebraicIndependent K (Sum.elim y t) := by
  apply entries_independent_of_full_trdeg
  have h := entries_trdeg_lower_bound (x := Sum.elim x t) id hi
  rw [Set.Sum.elim_range,IntermediateField.adjoin_union] at h ⊢
  rwa [field]

abbrev coords (y : Short L ι n n) := y ∘ (Subtype.val : ↥(strictIndices ι n) → Entry ι (Fin n) n)

structure SquareFrame (K : Type) [Field K] [Algebra K L] (x : Short L ι n n) where
  y : Short L ι n n
  free : AlgebraicIndependent K y
  same : IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range x)
  flags : ∀ i t (ht : t ≤ n), flag (cellFrame (cellOver L (coords y)) i) t =
    (columnPrefix x i ht).mulVecLin.range
  f : Generic K ι n →ₐ[K] L
  chart : Chart K (coords y) f
  columns : ∀ i j r, cellFrame (cellOver L (coords y)) i j r = f (geometricCell K ι n i j r)

theorem square_exists [IsAlgClosed L] [Fintype ι] (hi : AlgebraicIndependent K x) :
    Nonempty (SquareFrame K x) := by
  obtain ⟨y,hy,eq,h⟩ := unmix_square hi
  have hc : AlgebraicIndependent K (coords y) := hy.comp Subtype.val Subtype.val_injective
  obtain ⟨f,hf,hg⟩ := lift_entries hc
  have e : cellFrame (cellOver L (coords y)) = cellFrame y := by
    apply cellFrame_congr
    intro s
    rw [cellOver_strict,Algebra.algebraMap_self_apply]
    rfl
  exact ⟨y,hy,eq,fun i t ht => by rw [e]; exact h i t ht,f,hf,hg⟩

theorem SquareFrame.fixes (c : SquareFrame K x) (τ : L ≃ₐ[K] L) :
    Fixes τ c.y ↔ Fixes τ x := by
  constructor
  · intro h i
    apply fixed_adjoin τ h
    rw [c.same]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
  intro h i
  apply fixed_adjoin τ h
  rw [← c.same]
  exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)

structure ArrayAction (K : Type) [Field K] [Algebra K L] (x : Short L ι n n)
    (a : ι → Fin k → ℕ) (m : ℕ) (g : ι → Frame L (Fin n))
    (v : Geo K n m a ≃ ↥(solutions g a m)) : Prop where
  flags : ∀ i t (ht : t ≤ n), flag (g i) t = (columnPrefix x i ht).mulVecLin.range
  lift : ∀ σ, ∃ τ : L ≃ₐ[K] L, Fixes τ x ∧ ∀ P,
    (v (geometricAction K n m a σ P)).val = conjugatePlane τ (v P).val
  descend : ∀ τ : L ≃ₐ[K] L, Fixes τ x → ∃ σ, ∀ P,
    (v (geometricAction K n m a σ P)).val = conjugatePlane τ (v P).val

theorem array_action [CharZero K] [IsAlgClosed K] [IsAlgClosed L] [Fintype ι]
    (s : Shape a n m) (hi : AlgebraicIndependent K x) :
    ∃ g v, ArrayAction K x a m g v := by
  obtain ⟨c⟩ := square_exists hi
  obtain ⟨v,hv⟩ := flag_equiv s c.f c.chart c.columns
  refine ⟨_,v,c.flags,fun σ => ?_,fun τ hτ => ?_⟩
  · obtain ⟨τ,hτ,fix⟩ := subtuple_lift Subtype.val_injective c.free rfl c.chart σ
    refine ⟨τ,(c.fixes τ).mp fix,fun P => ?_⟩
    rw [hv,hv]
    exact (image_conjugate c.f σ τ hτ P.val).symm
  have hy := (c.fixes τ).mpr hτ
  obtain ⟨σ,hσ⟩ := descend_coordinates c.f _ c.chart τ (hy.comp Subtype.val)
  refine ⟨σ,fun P => ?_⟩
  rw [hv,hv]
  exact (image_conjugate c.f σ τ hσ P.val).symm

end ThreePlane.Exchange.Realize
