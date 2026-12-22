module

public import Schubert.PresentationCoefficient
public import Schubert.AlternantPieri

@[expose] public section

/-! # Descent of integration to the symmetric quotient -/

noncomputable section
namespace Schubert.Presentation
open MvPolynomial Finset Alternant

variable {k m s : ℕ}


variable [NeZero k]

theorem vanish (t : ℕ) (ht : m < t) (p : Sym k) :
    raw k m (H k t * p) = 0 := by
  change (delta k * (hsymm (Fin k) ℤ t * p.val)).coeff (exp (rect k m)) = 0
  rw [← mul_assoc,delta_mul]
  apply high_column _ 0
  simp only [weight,ite_true,Fin.val_zero,Nat.sub_zero]
  have h := NeZero.ne k
  omega

/-- Evaluate the degree by the rectangle coefficient, with descent
to the quotient proved on all multiples of all defining relations. -/
def integrate (k m : ℕ) [NeZero k] : Gr k m →+ ℤ :=
  degreeAux (raw k m) vanish

theorem integrate_mk (p : Sym k) :
    integrate k m (mk k m p) = integral m p.val := rfl

theorem integrate_product {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    integrate k m (∏ i, sigma k m (a i)) =
    integral m (∏ i, hsymm (Fin k) ℤ (a i)) := by
  simp only [sigma,← map_prod,integrate_mk]
  have h : (∏ i, H k (a i)).val = ∏ i, hsymm (Fin k) ℤ (a i) :=
    map_prod (symmetricSubalgebra (Fin k) ℤ).val (fun i => H k (a i)) univ
  rw [h]

theorem integrate_order {ι : Type*} [Fintype ι] (a : ι → ℕ) (e : Fin s ≃ ι) :
    integrate k m (∏ i, sigma k m (a i)) =
    integral m (∏ j, hsymm (Fin k) ℤ (a (e j))) := by
  rw [integrate_product,← Equiv.prod_comp e (fun i => hsymm (Fin k) ℤ (a i))]

end Schubert.Presentation
