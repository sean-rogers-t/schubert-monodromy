module

public import ThreeGlobal.ExchangeLRPositiveTight
public import ThreeGlobal.ExchangeLRPositiveTable
public import ThreeGlobal.ExchangeLRPositiveWeaken

/-!
# Positivity in arbitrary codimension for independent complex flags

The actual cells at an extremal plane give a top problem of positive
degree after one complementary coordinate condition. Removing excess
boxes from the attained labels preserves positivity of the product.
Conversely a positive coefficient supplies a solution to a complementary
top problem, so forgetting the additional flag gives a solution.
-/

@[expose] public section
noncomputable section
namespace ThreePlane.Compute.LR.Positive

open Module ThreePlane.Exchange
open Diag PairSystem Tangent Slice Product

variable {ι : Type} [Fintype ι] {n k m t : ℕ} {a : ι → Fin k → ℕ} {F : ι → Mat n n}

theorem nonempty_iff (s : Inside a n m) (e : Fin t ≃ ι) (hf : Free F) :
    (planes F a m).Nonempty ↔ ∃ z : Part k m, 0 < coefficient (parts s e) z := by
  refine ⟨fun sol => ?_,of_coefficient s e hf⟩
  obtain rfl := s.size
  obtain ⟨p,hp,b,r,le,d,non⟩ := tight_slice s hf sol
  apply weaken (parts_mono s r e le)
  obtain ⟨fin,card⟩ := left_count r hf hp d
  have ar : size (complement hp) + total b = k*m := by
    have u := size_dual_add (complement hp)
    rw [comp_size hp,d,add_comm] at u
    exact u
  refine ⟨dual (complement hp),?_⟩
  rw [coefficient_correct,dual_dual,top_parts r e _ ar]
  change 0 < ThreePlane.Duality.genericDegree ℚ (k+m) m (plus (Slice.label p) b)
  rw [← card]
  exact Nat.card_pos_iff.mpr ⟨non,fin⟩

theorem test_iff (s : Inside a n m) (e : Fin t ≃ ι) (hf : Free F) :
    test s e = true ↔ (planes F a m).Nonempty :=
  (test_spec s e).trans (nonempty_iff s e hf).symm

end ThreePlane.Compute.LR.Positive
