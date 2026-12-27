module

public import ThreeGlobal.BranchForgetExtend

/-!
# Lifting inertia on any injectively indexed block of coordinates
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange

namespace Branch

open MvPolynomial ThreePlane.Cover

variable {K L E I J : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    [Fintype I] [Fintype J] [CharZero K]

theorem inertia_equiv {x : I → L} (hi : AlgebraicIndependent K x) (e : J ≃ I)
    {v : J → E} {σ : L ≃ₐ[coordField K (x ∘ e)] L}
    (hs : σ ∈ inertiaAt K (x ∘ e) v) :
    ∃ τ ∈ inertiaAt K x (v ∘ e.symm), ∀ z, τ z = σ z := by
  let p : I → MvPolynomial J K := X ∘ e.symm
  have ep : aeval (x ∘ e) ∘ p = x := by
    funext i
    exact (aeval_X (R := K) (x ∘ e) (e.symm i)).trans (congrArg x (e.apply_symm_apply i))
  have ev : aeval v ∘ p = v ∘ e.symm := funext fun i => aeval_X (R := K) v (e.symm i)
  have ht : (entryIdeal K (v ∘ e.symm)).height = 1 := by
    rw [entryIdeal_height_eq_one_iff,e.symm.surjective.range_comp, Nat.card_congr e.symm]
    exact entryIdeal_height_eq_one_iff.mp (inertiaAt_height hs)
  rw [← ev] at ht ⊢
  exact inertiaAt_poly hi ep ht hs

/-- Affine inertia of the chosen coordinates lifts over all the
independent extra parameters, preserving the exact center and the
action on every label algebraic over the chosen coordinates. -/
theorem inertia_pick [IsAlgClosed K] [IsAlgClosed L]
    {x : I → L} (hi : AlgebraicIndependent K x) (u : J → I) (hu : Function.Injective u)
    {t : J → E} {σ : L ≃ₐ[coordField K (x ∘ u)] L} (hs : σ ∈ inertiaAt K (x ∘ u) t) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra K T) (v : I → T),
      entryIdeal K (v ∘ u) = entryIdeal K t ∧
      ∃ τ ∈ inertiaAt K x v, ∀ z, IsAlgebraic (coordField K (x ∘ u)) z → τ z = σ z := by
  classical
  let S := Set.range u
  let e : J ⊕ ↥(Sᶜ) ≃ I := (Equiv.sumCongr (Equiv.ofInjective u hu) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl S)
  let y := x ∘ (Subtype.val : ↥(Sᶜ) → I)
  have eq : Sum.elim (x ∘ u) y = x ∘ e := by funext i; cases i <;> rfl
  have h : AlgebraicIndependent K (Sum.elim (x ∘ u) y) := eq.symm ▸ hi.comp e e.injective
  obtain ⟨T,_,_,v,hv,τ,hτ,hz⟩ := inertia_sum h hs
  have p : ∃ τ ∈ inertiaAt K (x ∘ e) v,
      ∀ z, IsAlgebraic (coordField K (x ∘ u)) z → τ z = σ z := by
    rw [← eq]
    exact ⟨τ,hτ,hz⟩
  obtain ⟨a,ha,ea⟩ := p
  obtain ⟨b,hb,eb⟩ := inertia_equiv hi e ha
  refine ⟨T,inferInstance,inferInstance,v ∘ e.symm,?_,b,hb,
    fun z h => (eb z).trans (ea z h)⟩
  have ev : (v ∘ e.symm) ∘ u = v ∘ Sum.inl :=
    funext fun j => congrArg v (e.symm_apply_apply (Sum.inl j))
  rwa [ev]

end Branch

end ThreePlane.Exchange
