module

public import ThreeGlobal.RealizeAll

/-!
# Independent square matrices with additional parameters

An arbitrary subarray of a larger independent tuple gives the full action
even when the automorphisms have to fix every unused parameter. This lets
two different ambient dimensions share a single field of definition.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Simplify

open ThreePlane.Frame ThreePlane.Bridge ThreePlane.Cover Realize Realize.Spread

variable {K L ι J : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}

theorem subarray_action [CharZero K] [IsAlgClosed K] [IsAlgClosed L] [Fintype ι] [Finite J]
    {a : ι → Fin k → ℕ} (s : Shape a n m)
    {u : Entry ι (Fin n) n → J} (inj : Function.Injective u)
    {z : J → L} (free : AlgebraicIndependent K z) :
    ∃ (g : ι → Frame L (Fin n)) (v : Geo K n m a ≃ ↥(solutions g a m)),
      (∀ i t (ht : t ≤ n), flag (g i) t = (columnPrefix (z ∘ u) i ht).mulVecLin.range) ∧
      (∀ σ, ∃ τ : L ≃ₐ[K] L, Fixes τ z ∧ ∀ P,
        (v (geometricAction K n m a σ P)).val = conjugatePlane τ (v P).val) ∧
      ∀ τ : L ≃ₐ[K] L, Fixes τ z → ∃ σ, ∀ P,
        (v (geometricAction K n m a σ P)).val = conjugatePlane τ (v P).val := by
  classical
  obtain ⟨c⟩ := square_exists (free.comp u inj)
  obtain ⟨v,hv⟩ := flag_equiv s c.f c.chart c.columns
  refine ⟨_,v,c.flags,fun σ => ?_,fun τ hτ => ?_⟩
  · have joint := substitute (split_entries free inj) c.same
    let t : ↥(strictIndices ι n) → Entry ι (Fin n) n ⊕ ↥(Set.range u)ᶜ :=
      Sum.inl ∘ Subtype.val
    have it : Function.Injective t := Sum.inl_injective.comp Subtype.val_injective
    obtain ⟨τ,hτ,fix⟩ := subtuple_lift it joint rfl c.chart σ
    have fx := (c.fixes τ).mp (fun i => fix (.inl i))
    refine ⟨τ,fun j => ?_,fun P => ?_⟩
    · by_cases h : j ∈ Set.range u
      · obtain ⟨i,rfl⟩ := h
        exact fx i
      exact fix (.inr ⟨j,h⟩)
    rw [hv,hv]
    exact (image_conjugate c.f σ τ hτ P.val).symm
  have hy := (c.fixes τ).mpr (hτ.comp u)
  obtain ⟨σ,hσ⟩ := descend_coordinates c.f _ c.chart τ (hy.comp Subtype.val)
  refine ⟨σ,fun P => ?_⟩
  rw [hv,hv]
  exact (image_conjugate c.f σ τ hσ P.val).symm

end ThreePlane.Exchange.Simplify
