module

public import ThreeGlobal.ExchangeComplexityExponential

/-!
# Fixed short side

The exponent is independent of the flag count. We take a single
supremum height along all reductions, retaining one grade saving
even for both auxiliary degree computations.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}
open ThreePlane.Exchange.Algorithm.Extension Trace
namespace Joint
open Adaptive (unitFee thin)
open Product.Atlas.Exact (multiplier)

def scale (h : ℕ) := Product.Create.branchFactor h * Product.Grade.scale h

def exponent (a : ℕ) := 2 * orbitHeight a - 1

theorem scale_mono : Monotone scale := by
  intro a b hab
  apply Nat.mul_le_mul (Product.Hybrid.branchMono hab)
  unfold Product.Grade.scale
  gcongr

theorem fee_power (N : ℕ) (lo : h ≤ H) (hi : H ≤ a) :
    unitFee N h ≤ scale a * (N+1)^(H-1) :=
  (min_le_right ..).trans (Nat.mul_le_mul (scale_mono (lo.trans hi))
    (Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.sub_le_sub_right lo 1)))

theorem direct_stage (N : ℕ) (bound : H ≤ h) :
    stageFee .direct N H ≤
    menus h * (4 + 2 * scale (2*h)) * (N+1)^(2*h-1) := by
  let p := (N+1)^(h-1)
  have pos : 1 ≤ p := Nat.one_le_pow _ _ (Nat.succ_pos N)
  have layerBound : layer N H ≤ p := by
    apply (shapes_le ..).trans
    exact (Nat.pow_le_pow_left (by omega : N-1+1 ≤ N+1) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos N) (by omega))
  have one := Nat.add_le_add (fee_power N bound (show h ≤ 2*h by omega)) layerBound
  have pay : 1 + oneTest .direct N H + oneTest .direct N H + layer N H ≤
      (4 + 2 * scale (2*h)) * p := by
    apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add pos one) one) layerBound).trans_eq
    dsimp only [p]
    ring
  have tickets : Packed.menuBound N H ≤ menus h :=
    (min_le_left ..).trans ((menusAt_le N H).trans (menus_mono bound))
  have first := (shapes_mono (n := N) bound).trans (shapes_le ..)
  apply (Nat.mul_le_mul (Nat.mul_le_mul tickets first) pay).trans_eq
  rw [show 2*h-1 = h+(h-1) by omega,pow_add]
  dsimp only [p]
  ring

def powerFactor (a : ℕ) :=
  let h := orbitHeight a
  let C := scale (2*h)
  rounds a * (menus h * (4 + 2*C)) + (C + rounds a * (2*C)) + rounds a * (2*menus h)

theorem power_positive (ha : 0 < a) (N : ℕ) : N+1 ≤ (N+1)^exponent a := by
  have := le_orbitHeight a
  have : 1 ≤ exponent a := by unfold exponent; omega
  simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos N) this

theorem arm_power (a N : ℕ) : rounds a * ((N+2) * menusAt N (height a N)) ≤
    rounds a * (2 * menus (orbitHeight a)) * (N+1)^exponent a := by
  by_cases ha : a = 0
  · simp [ha,rounds]
  have big := power_positive (Nat.pos_of_ne_zero ha) N
  have nd : N+2 ≤ 2*(N+1)^exponent a := by omega
  have card := (menusAt_le N (height a N)).trans (menus_mono (min_le_right ..))
  apply (Nat.mul_le_mul_left (rounds a) (Nat.mul_le_mul nd card)).trans_eq
  ring

theorem direct_running (a N : ℕ) : running .direct a N ≤ powerFactor a * (N+1)^exponent a := by
  let h := orbitHeight a
  have ah : a ≤ h := le_orbitHeight a
  have hh : height a N ≤ h := min_le_right ..
  have top := fee_power N (show a ≤ 2*h by omega) le_rfl
  have aux := fee_power N (Nat.mul_le_mul_left 2 hh) le_rfl
  have stage := Nat.mul_le_mul_left (rounds a) (direct_stage N hh)
  apply (Nat.add_le_add (Nat.add_le_add stage
    (Nat.add_le_add top (Nat.mul_le_mul_left (rounds a) (Nat.mul_le_mul_left 2 aux))))
    (arm_power a N)).trans_eq
  dsimp only [powerFactor,exponent,h]
  ring

theorem thin_power (a N : ℕ) : thin a N ≤ 2 * (N+1)^exponent a := by
  by_cases ha : a = 0
  · apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.one_le_pow (exponent a) (N+1) (Nat.succ_pos N)))
    simp [thin,ha]
  have b := power_positive (Nat.pos_of_ne_zero ha) N
  simp only [thin,ite_eq_right ha]
  omega

theorem direct_job (a N d : ℕ) :
    perJob .direct a N d ≤ (d+1) * (2 + powerFactor a) * (N+1)^exponent a := by
  apply max_le
  · apply (Nat.mul_le_mul_left (d+1) (thin_power a N)).trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  · simp only [reserve,setupFee,mul_zero,add_zero]
    apply (Nat.mul_le_mul_left d (direct_running a N)).trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.le_add_left ..))

def fixedFactor (a : ℕ) := (a / 2 + 1) * (2 + powerFactor a)

/-- One flag-count factor, with no flag-count dependence in the ambient exponent. -/
theorem fixed (k m : ℕ) (l : Partitions) :
    spent k m l ≤ (l.length+1) * fixedFactor (min k m) * (k+m+1)^exponent (min k m) := by
  apply (spent_le ..).trans
  apply (min_le_left ..).trans
  have t : Trace.depth k m l.length ≤ min k m / 2 + 1 := Nat.add_le_add_right (min_le_left ..) 1
  apply (Nat.mul_le_mul t (direct_job ..)).trans_eq
  unfold fixedFactor
  ring

end Joint
end ThreePlane.Compute.LR.Complexity
