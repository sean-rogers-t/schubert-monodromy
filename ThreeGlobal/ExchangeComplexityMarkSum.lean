module

public import ThreeGlobal.ExchangeComplexityMark

/-! A positive common rank bounds the sum of the marked codimensions. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Separation

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality ThreePlane.Bridge ThreePlane.Place

variable {ι : Type} {n : ℕ} [Fintype ι]

theorem mark_top (b : ι → Fin (n+1)) {H : ℕ} {z : VectorZ ι n}
    (cen : z none = H)
    (arms : ∀ i t, z (some (i,t)) = if b i ≤ t then (H : ℤ) else 0)
    (nn : 0 ≤ euler z (dims ι n - z)) (pos : 0 < H) :
    (H : ℤ) + (∑ i, ((n : ℤ) - (b i).val)) ≤ n := by
  let c := dims ι n - z
  have cn : c none = (n : ℤ) - H := by
    change (n : ℤ) - z none = _
    rw [cen]
  have each (i : ι) :
      armForm (fun t => z (some (i,t))) (fun t => c (some (i,t))) (c none) =
        -(H : ℤ) * ((n : ℤ) - (b i).val) := by
    let p := fun _ : Fin H => b i
    have marks : (fun t => z (some (i,t))) = fun t => (Pair.count p t : ℤ) := by
      funext t
      rw [arms]
      by_cases h : b i ≤ t <;> simp [Pair.count,p,h]
    have hit : c (some (i,b i)) = ((b i).val : ℤ) - H := by
      change ((b i).val : ℤ) - z (some (i,b i)) = _
      rw [arms,ite_eq_left le_rfl]
    rw [marks,armForm_count]
    simp only [p,hit,cn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  change 0 ≤ euler z c at nn
  rw [euler_arms,cen] at nn
  simp only [each,← Finset.mul_sum] at nn
  rw [cn,neg_mul,← sub_eq_add_neg,← mul_sub] at nn
  have nonneg := nonneg_of_mul_nonneg_right nn (show 0 < (H : ℤ) by omega)
  omega

end ThreePlane.Compute.LR.Separation
