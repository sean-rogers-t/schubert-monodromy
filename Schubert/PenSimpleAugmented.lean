module

public import Schubert.PenSimpleSpan

@[expose] public section

/-!
# Uniform surjectivity after adjoining the pencil direction

Eliminate the scalar, the source coordinates and a normalized functional
annihilating the image. This does not require equal source and target dimensions.
-/

noncomputable section
namespace Schubert.PenSimple
open MvPolynomial FrameMap

universe u
variable (k : Type u) [Field k] {α β ι J : Type u}
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  (σ : TgtIdx α β a ≃ J) (e : J → Prop) [DecidablePred e]

private abbrev Slots (J S T : Type u) := (J ⊕ J) ⊕ Option (S ⊕ T ⊕ T)

section

variable [DecidableEq (SrcIdx α β a)]

private def equations {A : Type u} [CommRing A]
    (p : Slots J (SrcIdx α β a) (TgtIdx α β a) → A) :=
  augmentedTests σ e (fun j => p (.inl (.inl j))) (fun j => p (.inl (.inr j)))
    (p (.inr none)) (fun i => p (.inr (some (.inl i))))
    (fun i => p (.inr (some (.inr (.inl i))))) (fun i => p (.inr (some (.inr (.inr i)))))

private theorem eval_equations {K : Type u} [Field K] [Algebra k K]
    (p : Slots J (SrcIdx α β a) (TgtIdx α β a) → K) :
    aeval p ∘ equations σ e (X : _ → MvPolynomial _ k) = equations σ e p := by
  unfold equations
  rw [show ⇑(aeval p : MvPolynomial _ k →ₐ[k] K) =
    ⇑(aeval p : MvPolynomial _ k →ₐ[k] K).toRingHom from rfl, map_augmentedTests]
  simp only [Function.comp_def, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X]

private theorem exclude [CharZero k] :
    ∃ R : MvPolynomial (J ⊕ J) k, R ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K]
        (p : Slots J (SrcIdx α β a) (TgtIdx α β a) → K),
        aeval (p ∘ Sum.inl) R ≠ 0 → equations σ e p ≠ 0 := by
  let f := equations σ e (X : _ → MvPolynomial _ k)
  have good (K : Type u) [Field K] [Algebra k K]
      (p : Slots J (SrcIdx α β a) (TgtIdx α β a) → K)
      (h : AlgebraicIndependent k (p ∘ Sum.inl)) : ∃ q ∈ Set.range f, aeval p q ≠ 0 := by
    let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have hn : equations σ e p ≠ 0 := by
      apply augmentedTests_nonzero (k := k)
      have eq : Sum.elim (fun j => p (.inl (.inl j))) (fun j => p (.inl (.inr j))) =
          p ∘ Sum.inl := by funext j; cases j <;> rfl
      exact eq.symm ▸ h
    rw [← eval_equations k] at hn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact ⟨f i, Set.mem_range_self i, hi⟩
  obtain ⟨R, hR, h⟩ := PenAvoid.eliminate Sum.inl (Set.range f) good
  refine ⟨R, hR, ?_⟩
  intro K _ _ p hp
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h K p hp
  intro zero
  rw [← eval_equations k] at zero
  exact hi (congrFun zero i)

end

/-- The differential and the pencil velocity span the target simultaneously
at all lifts over all extensions of the coefficient field. -/
theorem augmented_ext [CharZero k] :
    ∃ R : MvPolynomial (J ⊕ J) k, R ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (x v : J → K),
        aeval (Sum.elim x v) R ≠ 0 →
        ∀ (t : K) (z : SFrame K α β a),
          values z = PenAvoid.affine e x v t ∘ σ →
          ∀ u : Target K α β (fun i => Fintype.card β - a i),
            ∃ (w : SFrame K α β a) (s : K), differential z w =
              u + s • (tEquiv (a := a)).symm (fun j => if e (σ j) then v (σ j) else 0) := by
  classical
  obtain ⟨R, hR, h⟩ := exclude k σ e
  refine ⟨R, hR, ?_⟩
  intro K _ _ x v hp t z hz
  apply augmented_of_tests σ e x v t z hz
  intro l c
  let p : Slots J (SrcIdx α β a) (TgtIdx α β a) → K := Sum.elim (Sum.elim x v)
    (fun i => i.elim t (Sum.elim (sEquiv (a := a) z) (Sum.elim l c)))
  exact h K p hp

/-- Every target velocity lifts after addition of a multiple of the pencil direction. -/
theorem augmented [CharZero k] :
    ∃ R : MvPolynomial (J ⊕ J) k, R ≠ 0 ∧
      ∀ x v : J → k, aeval (Sum.elim x v) R ≠ 0 →
        ∀ (t : k) (z : SFrame k α β a),
          values z = PenAvoid.affine e x v t ∘ σ →
          ∀ u : Target k α β (fun i => Fintype.card β - a i),
            ∃ (w : SFrame k α β a) (s : k), differential z w =
              u + s • (tEquiv (a := a)).symm (fun j => if e (σ j) then v (σ j) else 0) := by
  obtain ⟨R, hR, h⟩ := augmented_ext k σ e
  exact ⟨R, hR, h k⟩

end Schubert.PenSimple

