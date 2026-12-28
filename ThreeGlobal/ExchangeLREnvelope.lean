module

public import ThreeGlobal.ExchangeLRCostTotal

/-!
# Uniform polynomial for smaller terminal calls

Fix a side bound `a`. The degree in the number of labels is at most
two. In the ambient dimension the search has degree at most `2H+1`,
the auxiliary degree calculations at most `2H` and the arm generators
at most one, where `H = heightLimit a`. No relation between the smaller
call's ambient dimension and its number of labels is required.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast.Cost

variable {k n f a N d h H : ℕ}

/-- One multiplication at height at most `H`, using the batched bound. -/
def batchBound (N H : ℕ) :=
  Product.Create.branchFactor H * (1 + H + 2^H) * (N+1)^H

/-- Attempted ticket and state pairs across all centers and active rounds. -/
def pairBound (a N d : ℕ) :=
  let H := heightLimit a
  (a/2-1) * (d * (d*H*N+1) * Tight.menus H * (N+1)^H)

/-- An explicit polynomial in `N` and `d` at fixed `a`. -/
def envelope (a N d : ℕ) :=
  let H := heightLimit a
  let q := a/2-1
  let B := batchBound N H
  pairBound a N d * (1+B+B) +
    (d * batchBound N a + q * (2 * (d * batchBound N (2*H)))) +
    q * (d * nodeBound N H)

theorem heightLimit_mono : Monotone heightLimit := by
  intro k a hk
  exact Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) hk

private theorem powers (hn : n ≤ N) (hh : h ≤ H) : (n+1)^h ≤ (N+1)^H :=
  (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos N) hh)

theorem batchBound_le (hn : n ≤ N) (hh : h ≤ H) :
    Product.Hybrid.ceiling n h ≤ batchBound N H := by
  apply (Product.Hybrid.ceiling_batched n h).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul (Product.Hybrid.branchMono hh)
    (Nat.add_le_add (Nat.add_le_add_left hh _) (Nat.pow_le_pow_right Nat.zero_lt_two hh)))
    (powers hn hh)

theorem pairBound_le (hk : k ≤ a) (hn : n ≤ N) (hf : f ≤ d) :
    tight k n f ≤ pairBound a N d := by
  have hh := heightLimit_mono hk
  apply (tight_le_pow k n f).trans
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul hf (Nat.add_le_add (Nat.mul_le_mul
      (Nat.mul_le_mul ((Nat.sub_le f 1).trans hf) hh) hn) le_rfl))
    (Tight.menus_mono hh)) (powers hn hh))

theorem nodeBound_mono (hn : n ≤ N) (hh : h ≤ H) : nodeBound n h ≤ nodeBound N H := by
  unfold nodeBound
  gcongr <;> omega

theorem polynomial_le (hk : k ≤ a) (hn : n ≤ N) (hf : f ≤ d) :
    polynomial k n f ≤ envelope a N d := by
  have hh := heightLimit_mono hk
  have q : k/2-1 ≤ a/2-1 := by omega
  have bi : binary n (heightLimit k) ≤ batchBound N (heightLimit a) := batchBound_le hn hh
  have degree {u v : ℕ} (hu : u ≤ v) : one n f u ≤ d * batchBound N v :=
    Nat.mul_le_mul ((Nat.sub_le f 2).trans hf) (batchBound_le hn hu)
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul (pairBound_le hk hn hf) (Nat.add_le_add (Nat.add_le_add le_rfl bi) bi))
    (Nat.add_le_add (degree hk)
      (Nat.mul_le_mul q (Nat.mul_le_mul_left _ (degree (Nat.mul_le_mul_left 2 hh))))))
    (Nat.mul_le_mul q (Nat.mul_le_mul hf (nodeBound_mono hn hh)))

end ThreePlane.Compute.LR.Fast.Cost
