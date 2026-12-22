module

public import Schubert.UniversalChern
public import Schubert.PresentationNumber
public import Schubert.PresentationRectangle

@[expose] public section

/-!
# Determination of the intersection number just from Chern relations

For any commutative ring and any Chern classes obeying the Whitney
product for a bundle and its quotient in a trivial bundle, one top
product fixes the answer. No additive basis or presentation of the
ring, splitting map, or Pieri rule in it is needed.
-/

noncomputable section
namespace Schubert.Presentation
open MvPolynomial Finset Alternant

variable {k m s : ℕ}


namespace ChernPair

variable {R : Type*} [CommRing R] {S Q : ℕ → R}
    (h : ChernPair k m S Q)

theorem point_image : h.hom (point k m) = Q m ^ k := by
  rw [point_pow,map_pow,h.sigma_eq]

variable {ι : Type*} [Fintype ι] (a : ι → ℕ) (total : ∑ i, a i = k*m)

include h total in
theorem product [NeZero k] :
    ∏ i, Q (a i) = (number k m a : ℤ) • Q m ^ k := by
  have e := congrArg h.hom (product_formula k m a total)
  rw [map_prod,map_zsmul,h.point_image] at e
  simpa only [sigma_eq] using e

include h total in
theorem evaluation [NeZero k] (I : R →+ ℤ) (one : I (Q m ^ k) = 1) :
    I (∏ i, Q (a i)) = (number k m a : ℤ) := by
  rw [h.product a total,map_zsmul,one]
  simp

/-- The definitions specialize to the symmetric integral quotient itself. -/
theorem standard (k m : ℕ) :
    ChernPair k m (fun i => Presentation.mk k m ((-1)^i * E k i)) (sigma k m) := by
  refine ⟨?_,sigma_zero,fun _ h => sigma_high h,fun r hr _ => ?_⟩
  · simp [E_zero]
  have e := congrArg (Presentation.mk k m) (chern k hr)
  rw [map_sum,map_zero] at e
  refine (Finset.sum_congr rfl ?_).trans e
  intro i _
  rw [map_mul (Presentation.mk k m) ((-1)^i * E k i)]
  unfold entries
  split
  · rfl
  · rw [map_zero]

end ChernPair

end Schubert.Presentation
