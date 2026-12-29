module

public import ThreeGlobal.ExchangeComplexitySetup
public import ThreeGlobal.ExchangeComplexityLinear

/-!
# Compare two whole-computation strategies

Both solvers compact tickets and frontiers, and use the adaptive
product for degree computations. One computes its binary supports
on request. The other shares a tensor once per trial rectangle.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Complexity
open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm ThreePlane.Duality
open Fast Fast.Cost Tight

variable {ι : Type} {n m k h d a N H D : ℕ} {p : ι → Fin k → ℕ} {r : VectorZ ι n}

namespace Joint
open Adaptive (unitFee degreeBill)
inductive Route where
  | direct
  | shared
  deriving DecidableEq, Repr

open Route

def kernel : Route → Packed.Kernel
  | direct => Packed.dyadic
  | .shared => Product.Atlas.Det.kernel

def cost : Route → Fee
  | direct => fun x y => Product.Dyadic.transitionAdditions x y + Product.Atlas.tests x y
  | .shared => Product.Atlas.tests

def oneTest (route : Route) (N H : ℕ) :=
  match route with
  | direct => unitFee N H + layer N H
  | .shared => layer N H

theorem test_le (route : Route) (hn : n ≤ N) : Fits (cost route) n H (oneTest route N H) := by
  have read : Fits Product.Atlas.tests n H (layer N H) := by
    intro k m dim ht x y
    apply (Product.Atlas.tests_le x y).trans
    change Product.Hybrid.width k m ≤ layer N H
    unfold Product.Hybrid.width layer
    by_cases hk : k = 0
    · rw [hk,Nat.zero_sub,Nat.choose_zero_right]
      exact Nat.choose_pos (by omega)
    apply shapes_bound <;> omega
  cases route with
  | direct =>
    intro k m dim ht x y
    exact Nat.add_le_add (Adaptive.fit hn le_rfl dim ht x y) (read dim ht x y)
  | shared => exact @read

def setupFee (route : Route) (N H : ℕ) :=
  match route with
  | direct => 0
  | .shared => setup N H

def stageFee (route : Route) (N H : ℕ) :=
  let B := oneTest route N H
  Packed.menuBound N H * shapes N H * (1 + B + B + layer N H)

def running (route : Route) (a N : ℕ) :=
  let H := height a N
  rounds a * stageFee route N H +
    (unitFee N a + rounds a * (2 * unitFee N (2*H))) +
    rounds a * ((N+2) * menusAt N H)

def reserve (route : Route) (a N D : ℕ) :=
  D * running route a N + rounds a * setupFee route N (height a N)

variable [Fintype ι] [Encodable ι] [DecidableEq ι]

def expense (route : Route) (e : Fin d ≃ ι) (r : VectorZ ι n) :=
  Packed.round (cost route) e r +
    match route with
    | direct => 0
    | .shared => prepareAll e r

noncomputable def charge (route : Route) (s : Shape p n m) (e : Fin d ≃ ι) :=
  ((Packed.trace (kernel route) s e).map (expense route e)).sum +
    degreeBill s e + nodes s e

theorem rank_agreement (route : Route) (s : Shape p n m) (e : Fin d ≃ ι) :
    Packed.trace (kernel route) s e = Adaptive.path s e ∧
    ∀ x ∈ Adaptive.path s e, ∀ D, Packed.reduce (kernel route) e x D = Fast.reduce e x D := by
  rw [Packed.trace_eq,Adaptive.path_eq]
  refine ⟨rfl,fun x hx D => ?_⟩
  obtain ⟨o,_,many,_⟩ := trace_bound s e hx
  exact Packed.reduce_eq_fast _ _ o many D

theorem expense_bound (route : Route) (e : Fin d ≃ ι) (o : DP.Ordinary r)
    (many : 1 < Algorithm.degree r) (hr : (r none).toNat ≤ H) (hn : n ≤ N) (hd : d ≤ D) :
    expense route e r ≤ D * stageFee route N H + setupFee route N H := by
  apply Nat.add_le_add
  · apply (Packed.round_le_layer (test_le route hn) e o many hr hn le_rfl).trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd))).trans_eq
      (by simp only [stageFee,Nat.mul_assoc])
  cases route with
  | direct => exact le_rfl
  | shared => exact setup_le e o many hr hn

theorem charge_bound (route : Route) (s : Shape p n m) (e : Fin d ≃ ι)
    (hk : k ≤ a) (hn : n ≤ N) (hd : d ≤ D) :
    charge route s e ≤ reserve route a N D := by
  let H := height a N
  have estimate : ((Packed.trace (kernel route) s e).map (expense route e)).sum ≤
      rounds a * (D * stageFee route N H + setupFee route N H) := by
    rw [Packed.trace_eq]
    apply le_trans _ (Nat.mul_le_mul_right _ (path_length s e hk))
    apply items_bound
    intro x hx
    obtain ⟨o,_,many,_⟩ := trace_bound s e hx
    exact expense_bound route e o many (path_rank s e hk hn hx) hn hd
  apply (Nat.add_le_add (Nat.add_le_add estimate (Adaptive.degrees_bound s e hk hn hd))
    (nodes_bound s e hk hn hd)).trans_eq
  dsimp only [nodeCost,reserve,running,H]
  ring

end Joint
end ThreePlane.Compute.LR.Complexity
