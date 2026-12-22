module

public import Schubert.PresentationIntegral
public import Schubert.AlternantJacobi

@[expose] public section

/-!
# The Pieri rule in the symmetric quotient

The determinant uses the transpose of the usual Jacobi–Trudi matrix.
No Schubert multiplication law is imposed as a relation.
-/

noncomputable section
namespace Schubert.Presentation
open MvPolynomial Finset Alternant

variable {k m s : ℕ}


def inc (k : ℕ) : Sym k →+* MvPolynomial (Fin k) ℤ :=
  (symmetricSubalgebra (Fin k) ℤ).val.toRingHom

theorem inc_entry (r d : ℕ) : inc k (entries k r d) = h k r d := by
  unfold entries h
  split
  · rfl
  · exact map_zero _

theorem numerator (b : Fin k → ℕ) : delta k * inc k (schur b) = alt b := by
  rw [schur,RingHom.map_det]
  convert jacobiTrudi b using 3
  ext i j : 1
  exact inc_entry _ _

theorem schur_zero (k : ℕ) : schur (weight (0 : Fin k → ℕ)) = 1 := by
  apply Subtype.ext
  change inc k _ = 1
  apply mul_left_cancel₀ (nonzero_delta k)
  rw [numerator,mul_one]
  rfl

theorem det_kill {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin k) (Fin k) R) (j : Fin k) (zero : ∀ i, f (M i j) = 0) :
    f M.det = 0 := by
  rw [f.map_det]
  exact Matrix.det_eq_zero_of_column_eq_zero j zero

theorem out_of_bounds {x : Fin k → ℕ} (j : Fin k) (hx : m < x j)
    (anti : Antitone x) : mk k m (schur (weight x)) = 0 := by
  let z : Fin k := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  have high : m < x z := hx.trans_le (anti (show z ≤ j from Nat.zero_le _))
  refine det_kill (S:=Gr k m) (R:=Sym k) (mk k m)
    (Matrix.of fun (i j : Fin k) => entries k (weight x j) (k-1-i.val)) z ?_
  intro i
  change mk k m (entries k (weight x z) (k-1-i.val)) = 0
  have z0 : z.val = 0 := rfl
  have big : m < weight x z - (k-1-i.val) := by unfold weight; omega
  have le : k-1-i.val ≤ weight x z := by omega
  rw [entries,ite_eq_left le]
  exact sigma_high big

theorem schur_mul {x : Fin k → ℕ} (anti : Antitone x) (t : ℕ) :
    schur (weight x) * H k t =
      ∑ d : Strip x t, schur (weight (x + d.val.val)) := by
  apply (show Function.Injective (inc k) from fun _ _ h => Subtype.ext h)
  apply mul_left_cancel₀ (nonzero_delta k)
  rw [map_mul,← mul_assoc,numerator,map_sum,mul_sum]
  simp only [numerator]
  exact pieri anti _

theorem product_rule {x : Fin k → ℕ} (anti : Antitone x) (t : ℕ) :
    mk k m (schur (weight x)) * sigma k m t =
      ∑ d : Strip x t, mk k m (schur (weight (x + d.val.val))) := by
  rw [sigma,← map_mul,schur_mul anti,map_sum]

theorem point_degree [NeZero k] : integrate k m (point k m) = 1 := by
  rw [point,integrate_mk]
  change (delta k * inc k (schur (rect k m))).coeff (exp (rect k m)) = 1
  rw [numerator]
  exact self_coeff _ rect_inj

end Schubert.Presentation
