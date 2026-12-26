module
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # The scaled polynomial chart at infinity -/

@[expose] public section
noncomputable section
namespace ThreePlane.Place.Scale
open MvPolynomial
variable (K ι E : Type) [Field K] [Field E] [Algebra K E]
    [Algebra (MvPolynomial ι K) E]

abbrev Omega (E : Type) [Field E] := FractionRing (Polynomial E)

def t : Omega E := algebraMap (Polynomial E) (Omega E) Polynomial.X

def b : MvPolynomial (Option ι) K →ₐ[K] Omega E :=
  aeval (R := K) (fun j : Option ι =>
    j.elim (t E) (fun i => t E * algebraMap E (Omega E) (algebraMap (MvPolynomial ι K) E (X i))))

theorem b_none : b K ι E (X none) = t E := by simp [b]
theorem b_some (i : ι) : b K ι E (X (some i)) =
    t E * algebraMap E (Omega E) (algebraMap (MvPolynomial ι K) E (X i)) := by simp [b]

theorem t_ne_zero : t E ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial E) (Omega E))).mpr Polynomial.X_ne_zero

end ThreePlane.Place.Scale
