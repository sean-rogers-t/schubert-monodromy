module

public import Schubert.PresentationShape
public import Schubert.AlternantCoefficient

@[expose] public section

/-!
# Coefficient functionals dual to the Schur classes in the rectangle
-/

noncomputable section
namespace Schubert.Presentation
open MvPolynomial Finset Alternant

variable {k m s : ℕ}


def rawAt (y : Shape k m) : Sym k →+ ℤ where
  toFun p := (delta k * p.val).coeff (exp (weight y.val))
  map_zero' := by simp
  map_add' p q := by simp [mul_add]

variable [NeZero k]

theorem zero_at (y : Shape k m) (t : ℕ) (ht : m < t) (p : Sym k) :
    rawAt y (H k t * p) = 0 := by
  change (delta k * (hsymm (Fin k) ℤ t * p.val)).coeff (exp (weight y.val)) = 0
  rw [← mul_assoc,delta_mul]
  apply high_column_of y.val y.property.2 _ 0
  simp only [weight,ite_true,Fin.val_zero,Nat.sub_zero]
  have := NeZero.ne k
  omega

def atShape (y : Shape k m) : Gr k m →+ ℤ :=
  degreeAux (rawAt y) (zero_at y)

open scoped Classical in
theorem atShape_basis (y x : Shape k m) :
    atShape y (basisClass k m x) = if y = x then 1 else 0 := by
  change (delta k * inc k (schur (weight x.val))).coeff (exp (weight y.val)) = _
  rw [numerator,coeff_alt x.property.1 y.property.1]
  simp [Subtype.ext_iff]

theorem independent : LinearIndependent ℤ (basisClass k m) := by
  classical
  rw [linearIndependent_iff']
  intro U b h y hy
  have eq := congrArg (atShape y) h
  rw [map_sum,map_zero] at eq
  simp only [map_zsmul,atShape_basis] at eq
  simpa [hy] using eq

def rectangle (k m : ℕ) : Shape k m := ⟨fun _ => m,antitone_const,fun _ => le_rfl⟩

theorem integrate_eq : integrate k m = atShape (rectangle k m) := by
  ext p
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective p
  rfl

omit [NeZero k] in
theorem point_eq : point k m = basisClass k m (rectangle k m) := rfl

end Schubert.Presentation
