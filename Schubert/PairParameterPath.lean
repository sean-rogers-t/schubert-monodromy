module

public import Schubert.PairContinuousMove
public import Schubert.PairExistence
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# Joining independent complex tuples

Intersect the dependence locus with the complex line through the two
tuples. It is at most countable on that line. No openness or local
contractibility of the independence locus is necessary.
-/

noncomputable section
namespace Schubert.Analytic
open FrameMap Pair

theorem tuple_path {σ : Type} [Countable σ] {x y : σ → ℂ}
    (hx : AlgebraicIndependent ℚ x) (hy : AlgebraicIndependent ℚ y) :
    ∃ γ : Path x y, ∀ t, AlgebraicIndependent ℚ (γ t) := by
  have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  let bad := {t : ℂ | ¬AlgebraicIndependent ℚ (interpolate x y t)}
  have ct : bad.Countable := countable_exceptions hx y
  have h0 : 0 ∈ badᶜ := by simp [bad,hx]
  have h1 : 1 ∈ badᶜ := by simp [bad,hy]
  obtain ⟨p,hp⟩ := (ct.isPathConnected_compl_of_one_lt_rank rank).joinedIn _ h0 _ h1
  refine ⟨⟨⟨interpolate x y ∘ p,(interpolate_continuous x y).comp p.continuous⟩,
    ?_,?_⟩,fun t => not_not.mp (hp t)⟩
  · exact (congrArg (interpolate x y) p.source).trans (interpolate_zero _ _)
  · exact (congrArg (interpolate x y) p.target).trans (interpolate_one _ _)

variable {α β ι : Type} [Fintype α] [Fintype β] {a : ι → ℕ}

omit [Fintype α] in
theorem target_continuous {T : Type} [TopologicalSpace T] {u : T → TgtIdx α β a → ℂ}
    (h : Continuous u) : Continuous (fun t => (tEquiv (a:=a)).symm (u t)) := by
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
  · exact continuous_pi fun i => continuous_pi fun j => continuous_pi_iff.mp h (.inl (i,j))
  · exact continuous_pi fun i => continuous_pi fun j =>
      continuous_pi_iff.mp h (.inr (.inl (i,j)))
  · exact continuous_pi fun i => continuous_matrix fun r j =>
      continuous_pi_iff.mp h (.inr (.inr (.inl ⟨i,r,j⟩)))
  exact continuous_pi fun i => continuous_matrix fun b j =>
    continuous_pi_iff.mp h (.inr (.inr (.inr ⟨i,b,j⟩)))

theorem base_connected (α β : Type) [Fintype α] [Fintype β] {ι : Type} [Fintype ι]
    (a : ι → ℕ) : PathConnectedSpace (Base ℂ α β a) := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  refine ⟨nonempty_base ℂ α β a,fun x y => ?_⟩
  obtain ⟨p,hp⟩ := tuple_path x.property y.property
  let v : unitInterval → Base ℂ α β a := fun t =>
    ⟨(tEquiv (a:=a)).symm (p t),by rw [LinearEquiv.apply_symm_apply]; exact hp t⟩
  have cv : Continuous v := (target_continuous p.continuous).subtype_mk _
  refine ⟨⟨⟨v,cv⟩,Subtype.ext ?_,Subtype.ext ?_⟩⟩
  · exact (congrArg (tEquiv (a:=a)).symm p.source).trans (LinearEquiv.symm_apply_apply _ _)
  · exact (congrArg (tEquiv (a:=a)).symm p.target).trans (LinearEquiv.symm_apply_apply _ _)

end Schubert.Analytic
