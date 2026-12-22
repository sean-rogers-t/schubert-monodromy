module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Ring.Divisibility.Basic

@[expose] public section

/-!
# The index in a transverse local equation

Suppose the pulled-back equation is a positive power of a local parameter
times a unit. A derivative transverse to that parameter detects index two
when the Jacobian has a simple zero. The local equation and the identification
of the Jacobian up to a unit are hypotheses of this calculation.
-/

namespace Schubert.RamificationIndex

variable {R : Type*} [CommRing R] {e : ℕ} {F t u J v : R}

/-- The product rule alone forces a double zero in the derivative of a
multiple of the cube. No cancellation or division by an integer is used. -/
theorem square_dvd_of_cube (D : R → R) (rule : ∀ a b, D (a * b) = a * D b + b * D a)
    (t z : R) : t ^ 2 ∣ D (t ^ 3 * z) := by
  have twice : t ∣ D (t ^ 2) := by
    rw [pow_two, rule]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  have thrice : t ^ 2 ∣ D (t ^ 3) := by
    rw [pow_succ t 2, rule]
    apply dvd_add (dvd_mul_right _ _)
    simpa only [pow_two] using mul_dvd_mul_left t twice
  rw [rule]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow t (by decide : 2 ≤ 3)) (D z))
    (dvd_mul_of_dvd_right thrice _)

/-- The index calculation for any map satisfying the product rule. -/
theorem index_eq_two_of_leibniz (D : R → R)
    (rule : ∀ a b, D (a * b) = a * D b + b * D a)
    (he : 0 < e) (form : F = t ^ e * u) (hu : IsUnit u)
    (ht : ¬ IsUnit t) (dt : IsUnit (D t))
    (first : t ∣ D F) (second : ¬ t ^ 2 ∣ D F) : e = 2 := by
  have ne_one : e ≠ 1 := by
    intro eq
    rw [form, eq, pow_one, rule] at first
    have divides := (dvd_add_right (dvd_mul_right t (D u))).mp first
    exact ht (isUnit_of_dvd_unit divides (hu.mul dt))
  by_contra ne_two
  obtain ⟨n, en⟩ := Nat.exists_eq_add_of_le (show 3 ≤ e by omega)
  apply second
  rw [form, en, pow_add, mul_assoc]
  exact square_dvd_of_cube D rule t (t ^ n * u)

variable {k : Type*} [CommSemiring k] [Algebra k R]

/-- A transverse derivative of order exactly one forces index two. -/
theorem index_eq_two (D : Derivation k R R)
    (he : 0 < e) (form : F = t ^ e * u) (hu : IsUnit u)
    (ht : ¬ IsUnit t) (dt : IsUnit (D t))
    (first : t ∣ D F) (second : ¬ t ^ 2 ∣ D F) : e = 2 :=
  index_eq_two_of_leibniz D (fun a b ↦ D.leibniz a b) he form hu ht dt first second

/-- Changing local frames may multiply the derivative by a unit. A simple
zero of this Jacobian still forces the same ramification index. -/
theorem index_eq_two_of_jacobian (D : Derivation k R R)
    (he : 0 < e) (form : F = t ^ e * u) (hu : IsUnit u)
    (ht : ¬ IsUnit t) (dt : IsUnit (D t))
    (jac : J = v * D F) (hv : IsUnit v)
    (first : t ∣ J) (second : ¬ t ^ 2 ∣ J) : e = 2 := by
  rw [jac, hv.dvd_mul_left] at first second
  exact index_eq_two D he form hu ht dt first second

end Schubert.RamificationIndex
