module

public import Schubert.PenAvoidSpread
public import Schubert.AnalyticPresent
public import Schubert.TransverseOpen
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! # A nonempty rational principal open of transverse frames -/

noncomputable section
namespace Schubert.PenAvoid
open MvPolynomial FrameMap FrameInputs Intrinsic Divisorial Analytic

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {a : ι → ℕ}
    (hk : 0 < Fintype.card α) (hm : 0 < Fintype.card β)
    (cap : ∀ i, a i ≤ Fintype.card β)
    (total : ∑ i, a i = Fintype.card α * Fintype.card β)

include hk cap total in
theorem near_good (x : TgtIdx α β a → ℂ)
    (hx : ∃ j : ∀ i, Function.Injective (frame ((tEquiv (a := a)).symm x) i),
      Transverse (a := a) (inputPoints ((tEquiv (a := a)).symm x) j)) :
    ∃ p : MvPolynomial (TgtIdx α β a) ℚ, aeval x p ≠ 0 ∧
      ∀ y : TgtIdx α β a → ℂ, aeval y p ≠ 0 →
        let F := (tEquiv (a := a)).symm y
        ∃ j : ∀ i, Function.Injective (frame F i), Transverse (a := a) (inputPoints F j) := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨p,hp,h⟩ := spread hk (unbranched ℚ α β a) x
    ⟨j,(transverse_iff ℚ hk cap total _).mp hj⟩
  refine ⟨p,hp,fun y hy => ?_⟩
  obtain ⟨i,hi⟩ := h ℂ y hy
  exact ⟨i,(transverse_iff ℚ hk cap total _).mpr hi⟩

include hk hm cap total in
theorem nonempty_good :
    ∃ p : MvPolynomial (TgtIdx α β a) ℚ, p ≠ 0 ∧
      ∀ y : TgtIdx α β a → ℂ, aeval y p ≠ 0 →
        let F := (tEquiv (a := a)).symm y
        ∃ j : ∀ i, Function.Injective (frame F i), Transverse (a := a) (inputPoints F j) := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨x,hx⟩ := exists_independent ℚ ℂ (TgtIdx α β a)
  have hi : AlgebraicIndependent ℚ (tEquiv (a := a) ((tEquiv (a := a)).symm x)) := by
    rwa [LinearEquiv.apply_symm_apply]
  obtain ⟨p,hp,h⟩ := near_good hk cap total x
    (goodOfBase hk hm cap total ⟨_,hi⟩).property
  exact ⟨p,fun he => hp (by rw [he,map_zero]),h⟩

end Schubert.PenAvoid
