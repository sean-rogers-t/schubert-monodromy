module

public import Schubert.NormalizeParam
public import Schubert.UniversalKernel

@[expose] public section

/-!
# Normalizing the polynomial parametrization

Work inside the field of fractions of the parameter ring. Rescale
coefficient vector i by the pivot of mark i. In the tensor sum this
cancels the normalization of the mark. In each equation block,
the adjugate change of rows preserves the relation.
-/

namespace Schubert.Param
open Framed MvPolynomial Matrix Augmented Slice

variable {k R F ι α β δ : Type*} [Field k] [CommRing R] [Field F] [Algebra k F]
  [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β] {a : ι → ℕ}

/-- A nonzero relation on the original matrix forces vanishing on the
normalized chart as long as all chosen pivots are invertible. -/
theorem normalized_vanishing (k : Type*) [Field k] [Algebra k F]
    (e : (ι × β) ≃ Out α β ι a) (φ : R →+* F) (hi : Function.Injective φ)
    (x : Labels α β ι δ a → R) (w : Matrix ι β R)
    (p : ι → α) (q : ∀ i, Fin (Fintype.card β - a i) → β)
    (hd : ∀ i, φ (markD x p i) ≠ 0)
    (he : ∀ i, φ (den (q i) (rowM x i)) ≠ 0)
    (hw : w ≠ 0)
    (hm : (Matrix.of fun t i => x (.inl (.inl (t,i)))) * w = 0)
    (hr : ∀ i h, (fun r => rowM x i h r) ⬝ᵥ (fun r => w i r) = 0) :
    aeval (fun l : Index p q δ => normalize φ x p q l.val)
      (restrict k p q δ (jacobian k δ e)) = 0 := by
  have hp (i : ι) : normalize φ x p q (.inl (.inl (p i,i))) = 1 :=
    div_self (hd i)
  have hq (i : ι) (j l : Fin (Fintype.card β - a i)) :
      normalize φ x p q (.inl (.inr (⟨i,l⟩,q i j))) = if l = j then 1 else 0 := by
    rw [normalize, cleared_pivot]
    split
    · exact div_self (he i)
    · rw [map_zero,zero_div]
  rw [eval_of_pivots p q _ hp hq]
  let y : Matrix ι β F := Matrix.of fun i r => φ (markD x p i) * φ (w i r)
  apply jacobian_zero k e _ y
  · intro hy
    apply hw
    ext i r
    have h : φ (markD x p i) * φ (w i r) = 0 := congrArg (fun M => M i r) hy
    exact hi (((mul_eq_zero.mp h).resolve_left (hd i)).trans (map_zero φ).symm)
  · ext t r
    have h := congrArg (fun M => φ (M t r)) hm
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, map_zero, map_sum,
      map_mul] at h
    rw [Matrix.mul_apply, Matrix.zero_apply, ← h]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.of_apply, normalize, y]
    rw [← mul_assoc, div_mul_cancel₀ _ (hd i)]
  · intro i h
    let b := fun r => cleared (q i) (rowM x i) h r
    have hz : b ⬝ᵥ (fun r => w i r) = 0 :=
      cleared_zero (q i) (rowM x i) (fun r => w i r) (hr i) h
    calc
      _ = φ (markD x p i) / φ (den (q i) (rowM x i)) *
            φ (b ⬝ᵥ (fun r => w i r)) := by
          simp only [dotProduct, map_sum, map_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          simp only [normalize, y, Matrix.of_apply, b, div_eq_mul_inv]
          ac_rfl
      _ = 0 := by rw [hz, map_zero, mul_zero]

end Schubert.Param
