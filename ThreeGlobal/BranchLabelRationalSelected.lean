module

public import ThreeGlobal.BranchLabelRationalHorizontal

/-!
# Algebraic labels over a selected part of the base

The part of an independent coordinate tuple left after selecting the
diagonal entries is free over their coordinate field. The moved
coefficient criterion applies to that complementary tuple.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Exchange.Residual

open Branch

variable {K L I J : Type} [Field K] [Field L] [Algebra K L] [CharZero K] [IsAlgClosed L]

theorem selected_label {x : I → L} (S : Set I) (hi : AlgebraicIndependent K x)
    {w : L} (hw : ∀ σ : L ≃ₐ[K] L, (∀ j, σ (x j) = x j) →
      (∀ z : L, IsAlgebraic (coordField K (x ∘ (Subtype.val : S → I))) z → σ z = z) → σ w = w)
    {τ : L ≃ₐ[K] L} (hx : ∀ j, τ (x j) = x j) (ne : τ w ≠ w) :
    ∃ z : L, IsAlgebraic (coordField K (x ∘ (Subtype.val : S → I))) z ∧ τ z ≠ z ∧
      ∀ σ : L ≃ₐ[K] L, (∀ j, σ (x j) = x j) → σ w = w → σ z = z := by
  classical
  let y := x ∘ (Subtype.val : S → I)
  let u := x ∘ (Subtype.val : ↥(Sᶜ) → I)
  let E := coordField K y
  have free : AlgebraicIndependent E u := by
    apply independent_second
    have e : x ∘ Equiv.Set.sumCompl S = Sum.elim y u := by funext i; cases i <;> rfl
    rw [← e]
    exact hi.comp _ (Equiv.Set.sumCompl S).injective
  have fixes (σ : L ≃ₐ[K] L) (h : ∀ i, σ (x i) = x i) (a : E) :
      σ (algebraMap E L a) = algebraMap E L a := by
    have e : σ.toAlgHom.comp E.val = E.val := by
      apply IntermediateField.adjoin_algHom_ext K
      rintro _ ⟨i,rfl⟩
      exact h _
    exact DFunLike.congr_fun e a
  let f : L ≃ₐ[E] L := AlgEquiv.ofCommutes τ.toRingEquiv (fixes τ hx)
  have fixed (σ : L ≃ₐ[E] L) (h : ∀ i, σ (u i) = u i)
      (ha : ∀ z : L, IsAlgebraic E z → σ z = z) : σ w = w := by
    refine hw (σ.restrictScalars K) ?_ ha
    intro j
    by_cases hj : j ∈ S
    · exact σ.commutes (ThreePlane.Cover.fieldEntries K y ⟨j,hj⟩)
    exact h ⟨j,hj⟩
  obtain ⟨z,ha,hne,hz⟩ := moved_coefficient free fixed (τ := f) (fun _ => hx _) ne
  refine ⟨z,ha,hne,?_⟩
  intro σ h e
  let g : L ≃ₐ[E] L := AlgEquiv.ofCommutes σ.toRingEquiv (fixes σ h)
  exact hz g (fun _ => h _) e

end ThreePlane.Exchange.Residual
