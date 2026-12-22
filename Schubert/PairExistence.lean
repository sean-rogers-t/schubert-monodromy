module

public import Schubert.PairExceptional
public import Schubert.AnalyticFrames
public import Mathlib.Data.Rat.Encodable

@[expose] public section

/-!
# Independent input frames exist over uncountable fields

A countable coefficient field and a countable family of generators give
a countable algebra. Its algebraic elements in any larger field still
form a countable set. An uncountable field therefore has enough elements
of a transcendence basis for any finite tuple.
-/

noncomputable section
namespace Schubert.Analytic
open Polynomial

theorem exists_independent (k K σ : Type) [Field k] [Field K] [Algebra k K]
    [Countable k] [Uncountable K] [Countable σ] :
    ∃ x : σ → K, AlgebraicIndependent k x := by
  obtain ⟨ι,v,hv⟩ := exists_isTranscendenceBasis' k K
  have : Infinite ι := by
    constructor
    intro h
    let A := Algebra.adjoin k (Set.range v)
    have : Countable (MvPolynomial ι k) := AddMonoidAlgebra.coeff_injective.countable
    have : Countable A := hv.1.aevalEquiv.symm.injective.countable
    have : Countable (A[X]) :=
      AddMonoidAlgebra.coeff_injective.countable
    have alg : Algebra.IsAlgebraic A K := hv.isAlgebraic
    let J := {p : A[X] // p ≠ 0}
    let bad := fun p : J => {x : K | IsRoot (p.val.map (algebraMap A K)) x}
    have ct (p : J) : (bad p).Countable := by
      apply Set.Finite.countable
      apply finite_setOfPred_isRoot
      exact (Polynomial.map_ne_zero_iff (show Function.Injective (algebraMap A K)
        from Subtype.val_injective)).mpr p.property
    apply Set.not_countable_univ (α:=K)
    refine (Set.countable_iUnion ct).mono ?_
    intro x _
    obtain ⟨p,hp,he⟩ := alg.isAlgebraic x
    refine Set.mem_iUnion.mpr ⟨⟨p,hp⟩,?_⟩
    change eval x (p.map (algebraMap A K)) = 0
    rw [eval_map]
    exact he
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat σ
  let e := Infinite.natEmbedding ι
  exact ⟨v ∘ (e ∘ f),hv.1.comp _ (e.injective.comp hf)⟩

theorem nonempty_base (K α β : Type) [Field K] [CharZero K] [Uncountable K]
    [Fintype α] [Fintype β] {ι : Type} [Fintype ι] (a : ι → ℕ) :
    Nonempty (Base K α β a) := by
  obtain ⟨v,hv⟩ := exists_independent ℚ K (FrameMap.TgtIdx α β a)
  exact ⟨⟨(FrameMap.tEquiv (a:=a)).symm v,by rw [LinearEquiv.apply_symm_apply]; exact hv⟩⟩

theorem embeds (K E : Type) [Field K] [Field E] [CharZero K] [CharZero E]
    [Countable K] [Uncountable E] [IsAlgClosed E] :
    Nonempty (K →ₐ[ℚ] E) := by
  obtain ⟨ι,v,hv⟩ := exists_isTranscendenceBasis' ℚ K
  have : Countable ι := hv.1.injective.countable
  obtain ⟨w,hw⟩ := exists_independent ℚ E ι
  obtain ⟨f,_⟩ := FrameMap.match_basis hv hw
  exact ⟨f⟩

end Schubert.Analytic
