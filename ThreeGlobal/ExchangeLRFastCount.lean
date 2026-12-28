module

public import ThreeGlobal.ExchangeLRFastPin
public import ThreeGlobal.ExchangeLRHybridSupport

/-! Materialize the normalized partition rows once before performing adaptive multiplication. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Fast

open ThreePlane.Frame ThreePlane.Pair ThreePlane.Profile ThreePlane.Exchange
open ThreePlane.Exchange.Algorithm
variable {ι K L : Type} [Field K] [Field L] [Algebra K L] {n k m : ℕ}
    {ar : ι → Arrows n L} {X Y : Packet ι n L} {r w : VectorZ ι n}

open Product Saturate
variable {t : ℕ}

structure Rows (ι : Type) (k : ℕ) where
  atLabel : ι → Fin k → ℕ
  size : ℕ

@[noinline] def table (e : Fin t ≃ ι) (p : ι → Fin k → ℕ) : Rows ι k :=
  let a := Array.ofFn fun j => Array.ofFn (p (e j))
  ⟨fun i j =>
    let u := a[(e.symm i).val]'(by simp only [a,Array.size_ofFn]; exact Fin.isLt _)
    u[j.val]'(by simp only [u,a,Array.getElem_ofFn,Array.size_ofFn]; exact Fin.isLt _),t⟩

theorem table_eq (e : Fin t ≃ ι) (p : ι → Fin k → ℕ) : (table e p).atLabel = p := by
  funext i j
  simp [table]

variable [Fintype ι]

local instance admissibleDec (r w : VectorZ ι n) : Decidable (Admissible r w) := by
  unfold Admissible
  infer_instance

local instance shapeDec (p : ι → Fin k → ℕ) (n m : ℕ) : Decidable (Shape p n m) :=
  decidable_of_iff (n = k+m ∧ (∀ i j l, j ≤ l → p i l ≤ p i j) ∧
    (∀ i j, p i j ≤ m) ∧ (∑ i, ∑ j, p i j) = k*m)
    ⟨fun h => ⟨h.1,fun i _ _ => h.2.1 i _ _,h.2.2.1,h.2.2.2⟩,
      fun h => ⟨h.size,fun i _ _ z => h.rows i z,h.bound,h.area⟩⟩


def countShape (e : Fin t ≃ ι) (r : VectorZ ι n) (p : ι → Fin k → ℕ) : ℕ :=
  if s : Shape p n (n-k) then
    if Admissible r (ranks (heights s) k) then
      Product.Hybrid.degree (Product.ofShape s e)
    else 0
  else 0

def count (e : Fin t ≃ ι) (r : VectorZ ι n) : ℕ :=
  let p := table e (ordinary r)
  countShape e r p.atLabel

theorem count_eq (e : Fin t ≃ ι) (r : VectorZ ι n) :
    count e r = Saturate.degree e r := by
  simp only [count,table_eq]
  unfold countShape
  rw [show @Product.Hybrid.degree (centralDim r) (n-centralDim r) = Product.degree from
    funext Product.Hybrid.degree_eq]
  rfl

end ThreePlane.Compute.LR.Fast
