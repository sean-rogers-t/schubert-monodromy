module

public import ThreeGlobal.ExchangeUniCancel
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Intersecting univariate root sets without factoring

For a nonzero current modulus h, the returned common-root polynomial
is nonzero, even for a zero test polynomial. It need not be monic or
squarefree. Its roots are exactly the intersection, in every extension.
-/

@[expose] public section
namespace ThreePlane.Compute.Code

open Polynomial
variable {T : Type} [DecidableEq T]

def common : ℕ → Uni T → Uni T → Uni T
  | 0, p, q => if zero p then q else p
  | fuel+1, p, q =>
    if zero p then q else if zero q then p else
    if deg p = 0 then p else if deg q = 0 then q else
    if deg q ≤ deg p then common fuel (cancelTop p q) q
    else common fuel p (cancelTop q p)

def meet (p q : Uni T) : Uni T := common (deg p + deg q) p q

theorem common_ne (fuel : ℕ) (p q : Uni T) (h : readU p ≠ 0 ∨ readU q ≠ 0) :
    readU (common fuel p q) ≠ 0 := by
  induction fuel generalizing p q with
  | zero =>
    rw [common]
    split
    next e => exact h.resolve_left (not_not.mpr ((zero_iff p).mp e))
    next e => exact mt (zero_iff p).mpr e
  | succ n ih =>
    rw [common]
    split
    next e => exact h.resolve_left (not_not.mpr ((zero_iff p).mp e))
    next hp =>
      have p0 := mt (zero_iff p).mpr hp
      split
      · exact p0
      next hq =>
        have q0 := mt (zero_iff q).mpr hq
        split
        · exact p0
        split
        · exact q0
        split
        · exact ih _ _ (.inr q0)
        · exact ih _ _ (.inl p0)

theorem meet_ne {p : Uni T} (h : readU p ≠ 0) (q : Uni T) : readU (meet p q) ≠ 0 :=
  common_ne _ _ _ (.inl h)

variable {E : Type} [Field E] [Algebra (Base T) E]

theorem constant_ne (z : E) {p : Uni T} (hp : readU p ≠ 0) (hd : deg p = 0) :
    aeval z (readU p) ≠ 0 := by
  have e := eq_C_of_natDegree_eq_zero ((deg_eq p).symm.trans hd)
  rw [e,aeval_C]
  exact (_root_.map_ne_zero _).mpr (fun h => hp (e.trans (by rw [h,map_zero])))

theorem common_iff (z : E) (fuel : ℕ) (p q : Uni T) (h : deg p + deg q ≤ fuel) :
    aeval z (readU (common fuel p q)) = 0 ↔
      aeval z (readU p) = 0 ∧ aeval z (readU q) = 0 := by
  induction fuel generalizing p q with
  | zero =>
    rw [common]
    split
    next e => simp [(zero_iff p).mp e]
    next e => simp [constant_ne z (mt (zero_iff p).mpr e) (by omega)]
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
        next hd => simp [constant_ne z p0 hd]
        next hd =>
          split
          next he => simp [constant_ne z q0 he]
          next he =>
            split
            next le =>
              have d := cancel_drop q0 (Nat.pos_of_ne_zero hd) le
              rw [ih _ _ (by omega)]
              exact and_congr_left (fun hq' => cancel_roots q0 hq')
            next lt =>
              have d := cancel_drop p0 (Nat.pos_of_ne_zero he) (le_of_not_ge lt)
              rw [ih _ _ (by omega)]
              exact and_congr_right (fun hp' => cancel_roots p0 hp')

theorem meet_iff (z : E) (p q : Uni T) :
    aeval z (readU (meet p q)) = 0 ↔
      aeval z (readU p) = 0 ∧ aeval z (readU q) = 0 :=
  common_iff z _ _ _ le_rfl

end ThreePlane.Compute.Code
