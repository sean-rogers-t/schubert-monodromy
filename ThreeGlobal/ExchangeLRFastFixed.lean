module

public import ThreeGlobal.ExchangeLRFastBudget

/-! A polynomial candidate estimate whose exponents depend only on the smaller side. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open ThreePlane.Duality
variable [Fintype ι] [Encodable ι] [DecidableEq ι] {d : ℕ}
    {p : ι → Fin k → ℕ}

/-- Here the exponent R depends on the short side alone. -/
def fixed (k n d : ℕ) :=
  let R := 2^(k/2 - 2)*k
  (k/2 - 1) * (3*(n+1)*(d * ((2*n+2)^(R+1)) * ((d*n^2+1)*((2*n+2)^R)^2)))

theorem cap_depth (k m d : ℕ) : depth k m d ≤ k/2 := by
  rw [depth]
  split <;> omega

theorem budget_fixed (k m d : ℕ) : budget k m d ≤ fixed k (k+m) d := by
  have h := cap_depth k m d
  have hr : rowBound k m d ≤ 2^(k/2 - 2)*k :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right h _))
  unfold budget fixed amount
  dsimp only
  gcongr

/-- In the orientation chosen by `LR.orient`, k is the short side. -/
theorem candidates_fixed (s : Shape p n m) (e : Fin d ≃ ι) :
    candidates s e ≤ fixed k n d := by
  refine (candidates_le s e).trans ?_
  rw [s.size]
  exact budget_fixed ..


end ThreePlane.Compute.LR.Fast
