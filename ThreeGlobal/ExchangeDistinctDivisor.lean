module

public import ThreeGlobal.ExchangeUniMeet
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! The common-root computation preserves every common polynomial divisor,
including powers of a linear factor over an extension field. -/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial
variable {T E : Type} [DecidableEq T] [Field E] [Algebra (Base T) E]

local notation "ι" => algebraMap (Base T) E

private theorem cancel_dvd {s : E[X]} {p q : Uni T} (hq : readU q ≠ 0)
    (hs : s ∣ (readU q).map ι) :
    s ∣ (readU (cancelTop p q)).map ι ↔ s ∣ (readU p).map ι := by
  have nz : ι (readU q).leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero ι).mpr (leadingCoeff_ne_zero.mpr hq)
  rw [read_cancelTop,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_mul,map_C,dvd_sub_left (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left hs _) _),dvd_C_mul nz]

private theorem constant_dvd_all {s : E[X]} {p : Uni T} (hp : readU p ≠ 0)
    (hd : deg p = 0) (hs : s ∣ (readU p).map ι) (r : E[X]) : s ∣ r := by
  have eq := eq_C_of_natDegree_eq_zero ((deg_eq p).symm.trans hd)
  have nz : ι ((readU p).coeff 0) ≠ 0 :=
    (_root_.map_ne_zero ι).mpr (fun h => hp (eq.trans (by rw [h,map_zero])))
  rw [eq,map_C] at hs
  exact (dvd_C_mul nz).mp (dvd_mul_of_dvd_left hs r)

private theorem dvd_common (s : E[X]) (fuel : ℕ) (p q : Uni T)
    (h : deg p + deg q ≤ fuel) :
    s ∣ (readU (common fuel p q)).map ι ↔ s ∣ (readU p).map ι ∧ s ∣ (readU q).map ι := by
  induction fuel generalizing p q with
  | zero =>
    rw [common]
    split
    next e => simp [(zero_iff p).mp e]
    next e =>
      exact ⟨fun hs => ⟨hs,constant_dvd_all (mt (zero_iff p).mpr e) (by omega) hs _⟩,
        And.left⟩
  | succ n ih =>
    rw [common]
    split
    next e => simp [(zero_iff p).mp e]
    next hp =>
      have p0 := mt (zero_iff p).mpr hp
      split
      next e => simp [(zero_iff q).mp e]
      next hq =>
        have q0 := mt (zero_iff q).mpr hq
        split
        next hd => exact ⟨fun hs => ⟨hs,constant_dvd_all p0 hd hs _⟩,And.left⟩
        next hd =>
          split
          next he => exact ⟨fun hs => ⟨constant_dvd_all q0 he hs _,hs⟩,And.right⟩
          next he =>
            split
            next le =>
              have := cancel_drop q0 (Nat.pos_of_ne_zero hd) le
              rw [ih _ _ (by omega)]
              exact and_congr_left (fun hq' => cancel_dvd q0 hq')
            next lt =>
              have := cancel_drop p0 (Nat.pos_of_ne_zero he) (le_of_not_ge lt)
              rw [ih _ _ (by omega)]
              exact and_congr_right (fun hp' => cancel_dvd p0 hp')

theorem dvd_meet (s : E[X]) (p q : Uni T) :
    s ∣ (readU (meet p q)).map ι ↔ s ∣ (readU p).map ι ∧ s ∣ (readU q).map ι :=
  dvd_common s _ _ _ le_rfl

end ThreePlane.Compute.Code