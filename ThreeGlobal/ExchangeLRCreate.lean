module

public import ThreeGlobal.ExchangeLRProductEliminate

/-! Adding the first row by a signed Pieri combination. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Create

variable {k m : ℕ}

def tail (y : Part k m) (i : Fin k) : ℕ :=
  if h : i.val + 1 < k then get y ⟨i.val+1,h⟩ else 0

abbrev Choice (y v : Part k m) : Prop :=
  ∀ i, get v i ≤ tail y i ∧ tail y i ≤ get v i + 1

def amount (y v : Part k m) := size y - size v

def sign (y v : Part k m) : ℤ :=
  (-1 : ℤ)^((∑ i, tail y i) - size v)

def term (y z v : Part k m) : ℤ :=
  if Choice y v ∧ Strip v (amount y v) z then sign y v else 0

end ThreePlane.Compute.LR.Product.Create
