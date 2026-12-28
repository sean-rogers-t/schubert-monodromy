module

public import ThreeGlobal.ExchangeLRShiftBill
public import ThreeGlobal.ExchangeLREnvelope

/-!
# Uniform bounds using the shifted frontiers

The number of attempted pairs and each support budget have ambient
degree at most H. Multiplying gives degree at most 2H for all charges.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast.Cost

variable {k n f a N d h H : ℕ}

/-- Attempted ticket and state pairs across all centers and active rounds. -/
def shiftedPairBound (a N d : ℕ) :=
  let H := heightLimit a
  (a/2-1) * (d * (d*H*H+1) * Tight.menus H * (N+1)^H)

/-- An explicit polynomial in `N` and `d` at fixed `a`. -/
def shiftedEnvelope (a N d : ℕ) :=
  let H := heightLimit a
  let q := a/2-1
  let B := batchBound N H
  shiftedPairBound a N d * (1+B+B) +
    (d * batchBound N a + q * (2 * (d * batchBound N (2*H)))) +
    q * (d * nodeBound N H)

theorem shiftedPairBound_le (hk : k ≤ a) (hn : n ≤ N) (hf : f ≤ d) :
    shifted k n f ≤ shiftedPairBound a N d := by
  have hh := heightLimit_mono hk
  apply (shifted_le_pow k n f).trans
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul hf (Nat.add_le_add (Nat.mul_le_mul
      (Nat.mul_le_mul ((Nat.sub_le f 1).trans hf) hh) hh) le_rfl))
    (Tight.menus_mono hh)) ((Nat.pow_le_pow_left (Nat.succ_le_succ hn) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos N) hh)))

theorem shiftedPolynomial_le (hk : k ≤ a) (hn : n ≤ N) (hf : f ≤ d) :
    shiftedPolynomial k n f ≤ shiftedEnvelope a N d := by
  have hh := heightLimit_mono hk
  have q : k/2-1 ≤ a/2-1 := by omega
  have bi : binary n (heightLimit k) ≤ batchBound N (heightLimit a) := batchBound_le hn hh
  have degree {u v : ℕ} (hu : u ≤ v) : one n f u ≤ d * batchBound N v :=
    Nat.mul_le_mul ((Nat.sub_le f 2).trans hf) (batchBound_le hn hu)
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul (shiftedPairBound_le hk hn hf) (Nat.add_le_add (Nat.add_le_add le_rfl bi) bi))
    (Nat.add_le_add (degree hk)
      (Nat.mul_le_mul q (Nat.mul_le_mul_left _ (degree (Nat.mul_le_mul_left 2 hh))))))
    (Nat.mul_le_mul q (Nat.mul_le_mul hf (nodeBound_mono hn hh)))

theorem le_heightLimit (a : ℕ) : a ≤ heightLimit a :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos Nat.zero_lt_two)

theorem batchBound_scale (N H : ℕ) :
    batchBound N H = batchBound 0 H * (N+1)^H := by
  simp [batchBound]

theorem shiftedPairBound_scale (a N d : ℕ) :
    shiftedPairBound a N d ≤ shiftedPairBound a 0 1 * d^2 * (N+1)^(heightLimit a) := by
  let H := heightLimit a
  have len : d * (d*H*H+1) ≤ d * (d*H*H+d) := by
    cases d with
    | zero => simp
    | succ d => exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _)
  simp only [shiftedPairBound,Nat.zero_add,one_pow,one_mul,mul_one]
  calc
    _ ≤ (a/2-1) * (d * (d*H*H+d) * Tight.menus H * (N+1)^H) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ len))
    _ = _ := by dsimp [H]; ring

private theorem scaled_sum {x y u v D M : ℕ} (hx : x ≤ u*D*M) (hy : y ≤ v*D*M) :
    x+y ≤ (u+v)*D*M := by
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add hx hy

private theorem nodes_scale (a N d : ℕ) :
    (a/2-1) * (d * nodeBound N (heightLimit a)) ≤
      (a/2-1) * (1 * nodeBound 0 (heightLimit a)) * d^2 * (N+1)^(2*heightLimit a) := by
  by_cases z : a = 0
  · simp [z]
  have size : N+2 ≤ (0+2) * (N+1)^(2*heightLimit a) := by
    have lo := le_heightLimit a
    have p : N+1 ≤ (N+1)^(2*heightLimit a) := Nat.le_self_pow (by omega) _
    omega
  have one (b : ℕ) : (N+2) * b ≤ (0+2) * b * (N+1)^(2*heightLimit a) := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ size
  have scale : nodeBound N (heightLimit a) ≤ nodeBound 0 (heightLimit a) *
      (N+1)^(2*heightLimit a) := by
    unfold nodeBound
    rw [Nat.add_mul _ _ ((N+1)^(2*heightLimit a)),
      Nat.add_mul _ _ ((N+1)^(2*heightLimit a))]
    exact Nat.add_le_add (Nat.add_le_add (one _) (one _)) (one _)
  exact (Nat.mul_le_mul_left (a/2-1) (Nat.mul_le_mul
    (Nat.le_self_pow (by decide : 2 ≠ 0) d) scale)).trans_eq (by ring)

/-- The constant depends only on the short side. The square of d vanishes
on empty lists, as do all contributions to the general recurrence. -/
theorem shiftedEnvelope_le_pow (a N d : ℕ) :
    shiftedEnvelope a N d ≤ shiftedEnvelope a 0 1 * d^2 * (N+1)^(2*heightLimit a) := by
  let H := heightLimit a
  have fee : 1+batchBound N H+batchBound N H ≤
      (1+batchBound 0 H+batchBound 0 H)*(N+1)^H := by
    rw [batchBound_scale N H,Nat.add_mul,Nat.add_mul,one_mul]
    have p : 0 < (N+1)^H := Nat.pow_pos (Nat.succ_pos N)
    omega
  have degree {h : ℕ} (hh : h ≤ 2*H) :
      d * batchBound N h ≤ (1 * batchBound 0 h) * d^2 * (N+1)^(2*H) := by
    rw [batchBound_scale N h]
    exact (Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) d)
      (Nat.mul_le_mul_left (batchBound 0 h)
        (Nat.pow_le_pow_right (show 0 < N+1 by omega) hh))).trans_eq
        (by ring)
  refine scaled_sum (scaled_sum ?_ (scaled_sum (degree ((le_heightLimit a).trans (by
    change H ≤ 2*H
    omega))) ?_)) (nodes_scale a N d)
  · apply (Nat.mul_le_mul (shiftedPairBound_scale a N d) fee).trans_eq
    dsimp only [H]
    rw [two_mul,pow_add]
    ring
  apply (Nat.mul_le_mul_left (a/2-1) (Nat.mul_le_mul_left 2 (degree le_rfl))).trans_eq
  ring

end ThreePlane.Compute.LR.Fast.Cost
