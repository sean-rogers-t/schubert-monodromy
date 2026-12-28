module

public import ThreeGlobal.ExchangeLRShiftScore

/-!
# A single binomial bound with no ambient score factor

For the meeting and lower searches, a marked element of the first
subset pays for one factor of the ambient dimension. For the upper
search the shift of each arm gives a score width at most twice the
square of the height. All three bounds keep the same shape factor.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast.Cost.Shift

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm DP
open Tight (shapes shapes_bound)

variable {ι : Type} {n h : ℕ} {r c w : VectorZ ι n} {z : ℤ}

/-- Mark a selected element of the first rectangle. After removing it,
Vandermonde leaves one less ambient element and one less selected element. -/
theorem marked {a b i j : ℕ} (room : a+b ≤ n) :
    i * n * (a.choose i * b.choose j) ≤ a * (i+j) * n.choose (i+j) := by
  cases i with
  | zero => simp
  | succ i =>
    cases a with
    | zero => simp
    | succ a =>
      cases n with
      | zero => omega
      | succ n =>
        have p : a.choose i * b.choose j ≤ n.choose (i+j) :=
          choose_product.trans (Nat.choose_le_choose _ (by omega))
        calc
          _ = (n+1) * ((a+1).choose (i+1) * (i+1)) * b.choose j := by ring
          _ = (a+1) * ((n+1) * (a.choose i * b.choose j)) := by
            rw [← Nat.add_one_mul_choose_eq]
            ring
          _ ≤ (a+1) * ((n+1) * n.choose (i+j)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p)
          _ = _ := by
            rw [Nat.add_one_mul_choose_eq,show i.succ+j = i+j+1 by omega]
            ring

theorem regular_bound {a b i j g : ℕ} (room : a+b ≤ n) (small : a ≤ h)
    (height : i+j ≤ h) (gap : g ≤ n) (d : ℕ) :
    (d * (i*g) + 1) * a.choose i * b.choose j ≤
      (d * (2*h*h) + 1) * shapes n h := by
  have plain : a.choose i * b.choose j ≤ shapes n h :=
    choose_product.trans (shapes_bound room height)
  have scaled : i*g * (a.choose i * b.choose j) ≤ 2*h*h * shapes n h := by
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left i gap)).trans
    apply (marked room).trans
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) height) (shapes_bound le_rfl height)
  rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul,one_mul,one_mul,Nat.mul_assoc,Nat.mul_assoc d]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ scaled) plain

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Retain the existing limits on the two binary calls. -/
structure Trial (T : DP.Task ι n) (z : ℤ) (h : ℕ) : Prop where
  basic : Tight.Trial T z h
  retained : ∀ l : List ι,
    (DP.compute Product.transition Product.transition (T.offered z) l).length ≤
      (l.length * (2*h*h) + 1) * shapes n h

theorem meet_trial (o : Ordinary r) (b : (r none).toNat ≤ h) (hz : z ∈ trials r) :
    Trial (meetings r) z h := by
  refine ⟨Tight.meet_trial o b hz,fun l => ?_⟩
  have hc := o.central_range
  have hit := trial_center hz
  have ht := meet_center hit
  apply ((meet_limits o.right hit).compute_le l).trans
  rw [Int.toNat_mul ht.1 (show 0 ≤ (n : ℤ)-r none by omega)]
  change (l.length * _ + 1) * (r none).toNat.choose z.toNat *
    ((n : ℤ)-r none).toNat.choose (r none-z).toNat ≤ _
  exact regular_bound (by omega) b (by omega) (by omega) l.length

theorem down_trial (o : Ordinary r) (b : (r none).toNat ≤ h)
    (a : 0 ≤ c ∧ c ≤ dims ι n - r) (hz : z ∈ downTrials r) :
    Trial (downward r c) z h := by
  refine ⟨Tight.down_trial o b a hz,fun l => ?_⟩
  have hc := o.central_range
  have hit := down_bounds hz
  apply ((down_limits o.right a hit).compute_le l).trans
  rw [Int.toNat_mul hit.1 (show 0 ≤ (n : ℤ)-r none by omega)]
  change (l.length * _ + 1) * (r none).toNat.choose z.toNat * Nat.choose 0 0 ≤ _
  exact regular_bound (by omega) b (by omega) (by omega) l.length

theorem cap_trial (o : Ordinary r) (b : (r none).toNat ≤ h)
    (a : 0 ≤ w ∧ Inside.Increasing w ∧ w none ≤ 2*r none) (hz : z ∈ capTrials r) :
    Trial (upward r w) z h := by
  refine ⟨Tight.cap_trial o b a hz,fun l => ?_⟩
  have hc := o.central_range
  have hit := cap_bounds hz
  apply (upper_compute_shifted o.right ⟨a.1,a.2.1⟩ hit.1 l).trans
  have span : (w none * (z-r none)).toNat ≤ 2*h*h := by
    rw [Int.toNat_mul (a.1 none) (sub_nonneg.mpr hit.1.1)]
    have := a.2.2
    exact Nat.mul_le_mul (by omega) (by omega)
  exact Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left _ span) le_rfl)
    (shapes_bound (by omega) (by omega))

end ThreePlane.Compute.LR.Fast.Cost.Shift
