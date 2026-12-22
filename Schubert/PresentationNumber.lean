module

public import Schubert.PresentationTop
public import Schubert.AlternantIntegral

@[expose] public section

/-!
# Multiplicity of the point class

The number is given entirely in terms of the symmetric polynomials.
We prove that the signed coefficient is nonnegative, that it computes
the additive integration map on the quotient, and that it is the
unique integral multiple of the point in the product of special classes.
-/

noncomputable section
namespace Schubert.Presentation
open MvPolynomial Finset Alternant

variable {k m s : ℕ}


variable {ι : Type*} [Fintype ι]

def number (k m : ℕ) (a : ι → ℕ) : ℕ :=
  (integral m (∏ i, hsymm (Fin k) ℤ (a i))).toNat

variable (k m) (a : ι → ℕ)

theorem ordered (e : Fin s ≃ ι) :
    integral m (∏ i, hsymm (Fin k) ℤ (a i)) = (Pieri.degree k m (a ∘ e) : ℤ) := by
  rw [← Equiv.prod_comp e (fun i => hsymm (Fin k) ℤ (a i))]
  exact integral_eq _ _ _

theorem number_eq (e : Fin s ≃ ι) : number k m a = Pieri.degree k m (a ∘ e) := by
  rw [number,ordered k m a e,Int.toNat_natCast]

theorem nonnegative :
    0 ≤ integral m (∏ i, hsymm (Fin k) ℤ (a i)) := by
  rw [ordered k m a (Fintype.equivFin ι).symm]
  exact Int.natCast_nonneg _

theorem number_cast :
    (number k m a : ℤ) = integral m (∏ i, hsymm (Fin k) ℤ (a i)) :=
  Int.toNat_of_nonneg (nonnegative k m a)

variable [NeZero k]

theorem degree_formula :
    integrate k m (∏ i, sigma k m (a i)) = (number k m a : ℤ) := by
  rw [integrate_product,number_cast]

theorem product_formula (total : ∑ i, a i = k*m) :
    ∏ i, sigma k m (a i) = (number k m a : ℤ) • point k m := by
  exact (top_multiple a total).trans
    (congrArg (fun z : ℤ => z • point k m) (degree_formula k m a))

theorem product_iff (total : ∑ i, a i = k*m) (z : ℤ) :
    ∏ i, sigma k m (a i) = z • point k m ↔ z = (number k m a : ℤ) := by
  rw [product_formula k m a total]
  exact ⟨fun e => (point_injective e).symm,fun e => by rw [e]⟩

end Schubert.Presentation
