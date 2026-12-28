module

public import ThreeGlobal.ExchangeLRFastVisits

/-! Every extremal search in the generic recursion has bounded row count, with no oracle input. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open ThreePlane.Duality DP
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d : ℕ}
    {p : ι → Fin k → ℕ}

/-- Overcounting voluntary early exits in the degree-only test. -/
def trace (s : Shape p n m) (e : Fin d ≃ ι) :=
  visits e (depth k m (Fintype.card ι)) (ranks (heights s) k)
    (Product.degree (Product.ofShape s e))

omit [Encodable ι] in
theorem trace_length (s : Shape p n m) (e : Fin d ≃ ι) :
    (trace s e).length ≤ depth k m d - 1 := by
  have ed : Fintype.card ι = d := by rw [← Fintype.card_congr e,Fintype.card_fin]
  exact (visits_length e _ _ _).trans (by rw [ed])

def rowBound (k m d : ℕ) := 2^(depth k m d - 2)*k

theorem trace_bound (s : Shape p n m) (e : Fin d ≃ ι) {x : VectorZ ι n}
    (h : x ∈ trace s e) :
    Ordinary x ∧ Sizes e x ∧ 1 < Algorithm.degree x ∧
      (x none).toNat ≤ rowBound k m d := by
  let C := AlgebraicClosure ℚ
  obtain ⟨L,_,_,_,ar,hi,_⟩ := packet_bridge C s
  have q : Problem C ar (ranks (heights s) k) := ⟨hi,euler_shape s⟩
  have de : Product.degree (Product.ofShape s e) =
      Nat.card (Fiber ar (ranks (heights s) k)) :=
    (Product.generic_degree ℚ s e).symm.trans ((packet_degree ℚ s).symm.trans (degree_eq q))
  have v := visits_bound e (depth k m (Fintype.card ι)) q _ de x h
  rw [show Fintype.card ι = d by rw [← Fintype.card_congr e,Fintype.card_fin]] at v
  simpa only [rowBound,show (ranks (heights s) k none).toNat = k by exact Int.toNat_natCast k] using v


end ThreePlane.Compute.LR.Fast
