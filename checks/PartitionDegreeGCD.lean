import ThreeGlobal.ExchangeUniMeet
import Mathlib.FieldTheory.Minpoly.Field

/-!
An independent proof via arbitrary divisors instead of root evaluation.
This checks multiplicities as well as the underlying sets of zeros.
Only the top-cancellation identity and degree descent are shared with the
implementation's root proof.
-/
open ThreePlane.Compute ThreePlane.Compute.Code Polynomial
namespace DegreeReview.GCD
variable {T : Type} [DecidableEq T]

private theorem cancel_divisor (d : (Base T)[X]) (p q : Uni T)
    (hq : readU q ≠ 0) (hd : d ∣ readU q) :
    d ∣ readU (cancelTop p q) ↔ d ∣ readU p := by
  have u : IsUnit (C (readU q).leadingCoeff) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq))
  rw [read_cancelTop,dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _),
    u.dvd_mul_left]

private theorem constant_unit {p : Uni T} (hp : readU p ≠ 0) (hd : deg p = 0) :
    IsUnit (readU p) := by
  rw [eq_C_of_natDegree_eq_zero ((deg_eq p).symm.trans hd),isUnit_C,
    isUnit_iff_ne_zero,← hd,deg_eq,coeff_natDegree,leadingCoeff_ne_zero]
  exact hp

theorem common_divisor (d : (Base T)[X]) (fuel : ℕ) (p q : Uni T)
    (hf : deg p + deg q ≤ fuel) :
    d ∣ readU (common fuel p q) ↔ d ∣ readU p ∧ d ∣ readU q := by
  induction fuel generalizing p q with
  | zero =>
    rw [common]
    split
    next e => simp [(zero_iff p).mp e]
    next hp =>
      have u := constant_unit (mt (zero_iff p).mpr hp) (by omega)
      exact ⟨fun h => ⟨h,dvd_trans h u.dvd⟩,And.left⟩
  | succ n ih =>
    rw [common]
    split
    next e => simp [(zero_iff p).mp e]
    next hp =>
      have np := mt (zero_iff p).mpr hp
      split
      next e => simp [(zero_iff q).mp e]
      next hq =>
        have nq := mt (zero_iff q).mpr hq
        split
        next dp =>
          exact ⟨fun h => ⟨h,dvd_trans h (constant_unit np dp).dvd⟩,And.left⟩
        next dp =>
          split
          next dq =>
            exact ⟨fun h => ⟨dvd_trans h (constant_unit nq dq).dvd,h⟩,And.right⟩
          next dq =>
            split
            next le =>
              have := cancel_drop nq (Nat.pos_of_ne_zero dp) le
              rw [ih _ _ (by omega)]
              exact and_congr_left (cancel_divisor d p q nq)
            next lt =>
              have := cancel_drop np (Nat.pos_of_ne_zero dq) (le_of_not_ge lt)
              rw [ih _ _ (by omega)]
              exact and_congr_right (cancel_divisor d q p np)

theorem meet_divisor (d : (Base T)[X]) (p q : Uni T) :
    d ∣ readU (meet p q) ↔ d ∣ readU p ∧ d ∣ readU q :=
  common_divisor _ _ _ _ le_rfl

theorem meet_gcd (p q : Uni T) :
    Associated (readU (meet p q)) (GCDMonoid.gcd (readU p) (readU q)) := by
  apply associated_of_dvd_dvd
  · rw [dvd_gcd_iff, ← meet_divisor]
  rw [meet_divisor, ← dvd_gcd_iff]

theorem independent_nonzero {p : Uni T} (hp : readU p ≠ 0) (q : Uni T) :
    readU (meet p q) ≠ 0 := by
  intro h
  have hd := ((meet_divisor _ p q).mp (dvd_refl _)).1
  exact hp (zero_dvd_iff.mp (h ▸ hd))

theorem independent_roots {E : Type} [Ring E] [Algebra (Base T) E] (z : E) (p q : Uni T) :
    aeval z (readU (meet p q)) = 0 ↔
      aeval z (readU p) = 0 ∧ aeval z (readU q) = 0 := by
  simp only [← minpoly.dvd_iff,meet_divisor]

#print axioms meet_gcd
#print axioms independent_nonzero
#print axioms independent_roots

end DegreeReview.GCD
