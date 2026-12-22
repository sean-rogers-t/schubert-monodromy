import Schubert.BValBalance

open Schubert.BVal
#print scalar
#print signedOrder
#check scalar_order
#check balance_nat
#check balance
#print axioms scalar_order
#print axioms balance_nat
#print axioms balance

/-! One finite exceptional set is enough even when branch points,
Plücker tests and mark tests overlap. -/
section
open scoped Classical
variable {ι Y : Type*} [Fintype ι] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]

example (i : ι) (b : ι → ℕ) (k m s : ℕ) (R : Set Y) (W : ι → Set Y) (H : Set Y)
    (hR : R.Finite) (hW : ∀ j, (W j).Finite) (hH : H.Finite)
    (f : Y → ℂ) (T : Set Y) (hT : T.Finite)
    (h : ∀ y, LocalOrderOff f T y (signedOrder i b k m s (if y ∈ R then 1 else 0)
      (fun j => if y ∈ W j then 1 else 0) (if y ∈ H then 1 else 0))) :
    (R.ncard : ℤ) = ((s : ℤ) - k - m) * H.ncard +
      (∑ j, ((b j : ℤ) - 1) * (W j).ncard) + 2 * (W i).ncard :=
  balance i b k m s R W H hR hW hH (degree_zero_off f _ T hT h)

end

