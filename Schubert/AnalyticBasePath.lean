module

public import Schubert.AnalyticPresent

@[expose] public section

/-!
# Path connectivity of transverse frames

A line from an independent frame to an arbitrary good frame has only
countably many dependent parameters. Delete the bad parameters except
for the endpoint at the given good frame. The resulting path stays
entirely in the genuine transverse locus.
-/

noncomputable section
namespace Schubert.Analytic
open FrameMap Pair

theorem independent_path_to {σ : Type} [Countable σ] {x : σ → ℂ}
    (hx : AlgebraicIndependent ℚ x) (y : σ → ℂ) :
    ∃ γ : Path x y, ∀ t, AlgebraicIndependent ℚ (γ t) ∨ γ t = y := by
  have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  let bad := {t : ℂ | ¬AlgebraicIndependent ℚ (interpolate x y t)} \ {1}
  have ct : bad.Countable := (countable_exceptions hx y).mono Set.sdiff_subset
  have h0 : 0 ∈ badᶜ := by simp [bad,hx]
  have h1 : 1 ∈ badᶜ := by simp [bad]
  obtain ⟨p,hp⟩ := (ct.isPathConnected_compl_of_one_lt_rank rank).joinedIn _ h0 _ h1
  refine ⟨⟨⟨interpolate x y ∘ p,(interpolate_continuous x y).comp p.continuous⟩,
    ?_,?_⟩,?_⟩
  · exact (congrArg (interpolate x y) p.source).trans (interpolate_zero _ _)
  · exact (congrArg (interpolate x y) p.target).trans (interpolate_one _ _)
  intro t
  change AlgebraicIndependent ℚ (interpolate x y (p t)) ∨ interpolate x y (p t) = y
  by_cases he : p t = 1
  · exact Or.inr (by rw [he,interpolate_one])
  exact Or.inl (Classical.byContradiction fun h => hp t ⟨h,he⟩)

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}

theorem good_joined (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)
    (x : Base ℂ α β a) (y : Good α β a) :
    Joined (goodOfBase hk hm cap total x) y := by
  obtain ⟨γ,hγ⟩ := independent_path_to x.property (tEquiv (a:=a) y.val)
  let v := fun t => (tEquiv (a:=a)).symm (γ t)
  have hv (t) : ∃ h : ∀ i, Function.Injective (FrameInputs.frame (v t) i),
      Transverse (a:=a) (Intrinsic.inputPoints (v t) h) := by
    rcases hγ t with h|h
    · have hi : AlgebraicIndependent ℚ (tEquiv (a:=a) (v t)) := by
        unfold v
        rw [LinearEquiv.apply_symm_apply]
        exact h
      exact (goodOfBase hk hm cap total ⟨v t,hi⟩).property
    · have he : v t = y.val := (congrArg (tEquiv (a:=a)).symm h).trans
        (LinearEquiv.symm_apply_apply _ _)
      rw [he]
      exact y.property
  refine ⟨⟨⟨fun t => ⟨v t,hv t⟩,(target_continuous γ.continuous).subtype_mk _⟩,
    Subtype.ext ?_,Subtype.ext ?_⟩⟩
  · exact (congrArg (tEquiv (a:=a)).symm γ.source).trans (LinearEquiv.symm_apply_apply _ _)
  · exact (congrArg (tEquiv (a:=a)).symm γ.target).trans (LinearEquiv.symm_apply_apply _ _)

theorem good_connected (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β) :
    PathConnectedSpace (Good α β a) := by
  obtain ⟨x⟩ := (base_connected α β a).nonempty
  exact ⟨⟨goodOfBase hk hm cap total x⟩,fun y z =>
    (good_joined hk hm cap total x y).symm.trans (good_joined hk hm cap total x z)⟩

end Schubert.Analytic
