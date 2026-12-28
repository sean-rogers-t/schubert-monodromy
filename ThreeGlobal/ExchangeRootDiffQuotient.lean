module

public import ThreeGlobal.ExchangeUniCancel

/-!
# Exact division of univariate certificates up to a nonzero scalar

The dividend is a multiple of the divisor. Each leading term cancellation
updates the quotient accumulated so far with the same overall scale.
-/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial
variable {T : Type} [DecidableEq T] {p q : Uni T}

namespace ExactDivision

def advance (p q a : Uni T) : Uni T :=
  let o := Raw.ops (RF.ops T) Unit
  o.add (o.mul (Raw.con (lead q)) a) (shift (Raw.con (lead p)) (deg p - deg q))

def divide (q : Uni T) : ℕ → Uni T → Uni T → Uni T
  | 0, _, a => a
  | fuel+1, p, a =>
    if zero p then a else divide q fuel (cancelTop p q) (advance p q a)

private theorem advance_eq (p q a : Uni T) :
    readU (cancelTop p q) + readU q * readU (advance p q a) =
      C (readU q).leadingCoeff * (readU p + readU q * readU a) := by
  rw [read_cancelTop,advance]
  simp only [modelU.add,modelU.mul,read_shift,read_const,read_lead]
  rw [mul_add (readU q),mul_left_comm (readU q) (C (readU p).leadingCoeff),
    add_comm (readU q * _) _]
  rw [← add_assoc,sub_add_cancel,mul_add,mul_left_comm (readU q)]

private theorem zero_case (hp : readU p = 0) (q a : Uni T) :
    ∃ c : Base T, c ≠ 0 ∧ readU q * readU a = C c * (readU p + readU q * readU a) :=
  ⟨1,one_ne_zero,by rw [hp,zero_add,map_one,one_mul]⟩

private theorem divides_step (dv : readU q ∣ readU p) : readU q ∣ readU (cancelTop p q) := by
  rw [read_cancelTop]
  exact dvd_sub (dvd_mul_of_dvd_right dv _)
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

theorem divide_eq (hq : readU q ≠ 0) (pos : 0 < deg q)
    (fuel : ℕ) (p a : Uni T) (dv : readU q ∣ readU p) (le : deg p ≤ fuel) :
    ∃ c : Base T, c ≠ 0 ∧ readU q * readU (divide q fuel p a) =
      C c * (readU p + readU q * readU a) := by
  have small (r : Uni T) (dr : readU q ∣ readU r) (nz : readU r ≠ 0) :
      deg q ≤ deg r := by
    rw [deg_eq,deg_eq]
    exact natDegree_le_of_dvd dr nz
  induction fuel generalizing p a with
  | zero =>
    have z : readU p = 0 := by
      by_contra nz
      have := small p dv nz
      omega
    exact zero_case z q a
  | succ n ih =>
    rw [divide]
    split
    next e => exact zero_case ((zero_iff p).mp e) q a
    next e =>
      have less := small p dv (mt (zero_iff p).mpr e)
      have drop := cancel_drop hq (pos.trans_le less) less
      obtain ⟨c,hc,eq⟩ := ih _ (advance p q a) (divides_step dv) (by omega)
      refine ⟨c * (readU q).leadingCoeff,mul_ne_zero hc (leadingCoeff_ne_zero.mpr hq),?_⟩
      rw [eq,advance_eq,map_mul,mul_assoc]

end ExactDivision

/-- Quotient up to scale when q is a nonzero divisor of p. -/
def quotientU (p q : Uni T) : Uni T :=
  if deg q = 0 then p else ExactDivision.divide q (deg p) p []

theorem quotientU_eq (hq : readU q ≠ 0) (dv : readU q ∣ readU p) :
    ∃ c : Base T, c ≠ 0 ∧ readU q * readU (quotientU p q) = C c * readU p := by
  rw [quotientU]
  split
  next z =>
    have eq := eq_C_of_natDegree_eq_zero ((deg_eq q).symm.trans z)
    exact ⟨(readU q).coeff 0,fun h => hq (eq.trans (by rw [h,map_zero])),congrArg (· * readU p) eq⟩
  next nz =>
    have empty : readU ([] : Uni T) = 0 := by simp [readU,readM,Raw.read]
    obtain ⟨c,hc,eq⟩ := ExactDivision.divide_eq hq (Nat.pos_of_ne_zero nz) _ p [] dv le_rfl
    exact ⟨c,hc,by rwa [empty,mul_zero,add_zero] at eq⟩

end ThreePlane.Compute.Code
