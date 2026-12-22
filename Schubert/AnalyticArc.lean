module

public import Schubert.AnalyticAntipodal
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! # A transposition from an even complex arc

Pick a small radius outside the countable set of forbidden radii.
An antipodal path on that circle avoids every forbidden parameter
and stays in the neighborhood supporting the ordinary sheets.
-/

namespace Schubert.Analytic
open Set Topology Metric
open scoped Classical

theorem small_antipodes {s : Set ℂ} (bad : sᶜ.Countable) (W : Set ℂ) (hW : W ∈ 𝓝 (0 : ℂ)) :
    ∃ t : ℂ, t ≠ 0 ∧ JoinedIn (W ∩ s) t (-t) := by
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp hW
  have hn : ¬ Set.Ioo (0 : ℝ) ε ⊆ (fun t : ℂ => ‖t‖) '' sᶜ := by
    intro inc
    exact hε.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((bad.image _).mono inc))
  obtain ⟨r,⟨hr,re⟩,nr⟩ := Set.not_subset.mp hn
  have dim : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have h1 : (r : ℂ) ∈ sphere (0 : ℂ) r := by simp [abs_of_pos hr]
  have h2 : -(r : ℂ) ∈ sphere (0 : ℂ) r := by simp [abs_of_pos hr]
  obtain ⟨γ,hγ⟩ := (isPathConnected_sphere dim 0 hr.le).joinedIn _ h1 _ h2
  refine ⟨r,by exact_mod_cast hr.ne',γ,?_⟩
  intro t
  have n : ‖γ t‖ = r := by simpa [mem_sphere] using hγ t
  refine ⟨sub (by simpa [mem_ball,n] using re),?_⟩
  by_contra ht
  exact nr ⟨γ t,ht,n⟩

variable {E B : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace B]

theorem swap_of_arc (f : E → B) (s : Set B)
    (hcover : IsCoveringMap (s.restrictPreimage f))
    (d : ℕ) (count : ∀ b : s, Finite {x // s.restrictPreimage f x = b} ∧
      Nat.card {x // s.restrictPreimage f x = b} = d)
    (Z : ℂ → E) (hZ : Continuous Z) (hf : Continuous (f ∘ Z))
    (even : ∀ t, f (Z t) = f (Z (-t)))
    (ne : ∀ t, t ≠ 0 → Z t ≠ Z (-t)) (bad : {t | f (Z t) ∉ s}.Countable)
    (U : Fin (d-2) → E) (inj : Function.Injective U)
    (over : ∀ i, f (U i) = f (Z 0)) (charts : IsLocalHomeomorphOn f (Set.range U)) :
    ∃ b : s, ∃ γ : FundamentalGroup s b, (hcover.monodromyPerm b γ).IsSwap :=
  swap_of_antipodal f s hcover d count Z hZ hf even ne (small_antipodes bad) U inj over charts

end Schubert.Analytic
