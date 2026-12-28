module

public import ThreeGlobal.ExchangeLRCostNodes
public import ThreeGlobal.ExchangeLRTight

/-! Summing a specified arithmetic charge over the complete reduction. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast.Cost

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open ThreePlane.Duality
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d : ℕ}
    {p : ι → Fin k → ℕ}

def binary (n h : ℕ) := Product.Hybrid.ceiling n h

theorem supports (s : Shape p n m) (e : Fin d ≃ ι) :
    allRounds Product.Hybrid.transitionAdditions s e ≤
      tight k n d * (1 + binary n (heightLimit k) + binary n (heightLimit k)) := by
  apply allRounds_tight
  intro a b dim h x y
  exact (Product.Hybrid.transitionAdditions_budget x y).trans
    (Product.Hybrid.budget_le dim (h.trans (bound_le ..)))

/-- Components: one unit per attempted pair, the summands in both
support transitions and all top-degree calculations, and all nodes in
the local arm generators. Voluntary exits are overcounted. -/
noncomputable def charge (s : Shape p n m) (e : Fin d ≃ ι) :=
  allRounds Product.Hybrid.transitionAdditions s e + degrees s e + nodes s e

/-- All exponents and shifts involving H depend on the height alone. -/
def polynomial (k n d : ℕ) :=
  let H := heightLimit k
  tight k n d * (1 + binary n H + binary n H) +
    (one n d k + (k/2-1)*(2*one n d (2*H))) + (k/2-1)*(d*nodeBound n H)

/-- A count in the indicated arithmetic model, not a bit-time
complexity theorem or a bound on all evaluation steps. -/
theorem charge_le (s : Shape p n m) (e : Fin d ≃ ι) :
    charge s e ≤ polynomial k n d :=
  Nat.add_le_add (Nat.add_le_add (supports s e) (degrees_le s e)) (nodes_le s e)


end ThreePlane.Compute.LR.Fast.Cost
