module

public import Schubert.PenSimpleTests

@[expose] public section

/-!
# A principal open of pencils transverse to a frame chart

The auxiliary variables are the scalar parameter, the marked configuration
and a source velocity. Eliminate all three from the equations for tangency
at a critical point. The resulting open works over every field extension.
-/

noncomputable section
namespace Schubert.PenSimple
open MvPolynomial FrameMap Augmented

universe u
variable (k : Type u) [Field k] {α β ι J : Type u}
  [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
  (sq : (ι × β) ≃ Out α β ι a) (σ : TgtIdx α β a ≃ J)
  (e : J → Prop) [DecidablePred e]

private abbrev Index (J S : Type u) := (J ⊕ J) ⊕ Option (S ⊕ S)

section

variable [DecidableEq β] [DecidableEq ι]

private def system {A : Type u} [CommRing A] [Algebra k A]
    (p : Index J (SrcIdx α β a) → A) :=
  tests k sq σ e (fun j => p (.inl (.inl j))) (fun j => p (.inl (.inr j)))
    (p (.inr none)) (fun i => p (.inr (some (.inl i)))) (fun i => p (.inr (some (.inr i))))

private theorem evaluate {K : Type u} [Field K] [Algebra k K]
    (p : Index J (SrcIdx α β a) → K) :
    aeval p ∘ system k sq σ e (X : _ → MvPolynomial _ k) = system k sq σ e p := by
  unfold system
  rw [map_tests]
  simp only [Function.comp_def, aeval_X]

private theorem eliminate [CharZero k] :
    ∃ R : MvPolynomial (J ⊕ J) k, R ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (p : Index J (SrcIdx α β a) → K),
        aeval (p ∘ Sum.inl) R ≠ 0 → system k sq σ e p ≠ 0 := by
  let f := system k sq σ e (X : _ → MvPolynomial _ k)
  have good (K : Type u) [Field K] [Algebra k K] (p : Index J (SrcIdx α β a) → K)
      (h : AlgebraicIndependent k (p ∘ Sum.inl)) : ∃ q ∈ Set.range f, aeval p q ≠ 0 := by
    let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have hn : system k sq σ e p ≠ 0 := by
      apply tests_nonzero
      have eq : Sum.elim (fun j => p (.inl (.inl j))) (fun j => p (.inl (.inr j))) =
          p ∘ Sum.inl := by funext j; cases j <;> rfl
      exact eq.symm ▸ h
    rw [← evaluate] at hn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact ⟨f i, Set.mem_range_self i, hi⟩
  obtain ⟨R, hR, h⟩ := PenAvoid.eliminate Sum.inl (Set.range f) good
  refine ⟨R, hR, ?_⟩
  intro K _ _ p hp
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h K p hp
  intro zero
  rw [← evaluate] at zero
  exact hi (congrFun zero i)

end

include sq

/-- One polynomial condition gives transversality at every finite pencil
parameter and every point of the chart, over arbitrary field extensions. -/
theorem transverse_ext [CharZero k] :
    ∃ R : MvPolynomial (J ⊕ J) k, R ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (x v : J → K),
        aeval (Sum.elim x v) R ≠ 0 →
        ∀ (t : K) (z w : SFrame K α β a),
          values z = PenAvoid.affine e x v t ∘ σ →
          tEquiv (a := a) (differential z w) =
            (fun j => if e (σ j) then v (σ j) else 0) →
          Function.Bijective (differential z) := by
  classical
  obtain ⟨R, hR, h⟩ := eliminate k sq σ e
  refine ⟨R, hR, ?_⟩
  intro K _ _ x v hp t z w hz hw
  let p : Index J (SrcIdx α β a) → K := Sum.elim (Sum.elim x v)
    (fun i => i.elim t (Sum.elim (sEquiv (a := a) z) (sEquiv (a := a) w)))
  have hinj : Function.Injective (differential z) := by
    by_contra bad
    exact h K p hp ((tests_zero k sq σ e x v t z w).mpr ⟨bad, hz, hw⟩)
  have dim := (sourceChange sq z).finrank_eq.trans (targetChange z).finrank_eq.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hinj⟩

/-- If the pencil direction lifts at a point of this chart, that point is regular. -/
theorem transverse [CharZero k] :
    ∃ R : MvPolynomial (J ⊕ J) k, R ≠ 0 ∧
      ∀ x v : J → k, aeval (Sum.elim x v) R ≠ 0 →
        ∀ (t : k) (z w : SFrame k α β a),
          values z = PenAvoid.affine e x v t ∘ σ →
          tEquiv (a := a) (differential z w) =
            (fun j => if e (σ j) then v (σ j) else 0) →
          Function.Bijective (differential z) := by
  obtain ⟨R, hR, h⟩ := transverse_ext k sq σ e
  exact ⟨R, hR, h k⟩

end Schubert.PenSimple

