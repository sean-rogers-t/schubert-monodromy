module

public import ThreeGlobal.ExchangeLRZeta
public import ThreeGlobal.ExchangeLRBoxQueryCost
public import ThreeGlobal.ExchangeLRCreateCostRun

/-!
# A batched horizontal-strip operator

Compare full scans with a materialized transform and bounded
inclusion-exclusion queries. The equality needs no assumption about
the support of the input data. Only the indicated area is read.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Range

variable {k m : ℕ}

def tableCost (k m a b : ℕ) : ℕ :=
  a + k * (k+m).choose k + b * 2^(min k (m+1))

def cost (k m a b : ℕ) : ℕ := min (b*a) (tableCost k m a b)

theorem query_row (I : Index k m) (a : ℕ) (f : Part k m → ℕ) (z : Part k m) :
    query (zeta I (memo (bucket I.layers a) f)) z = liftRow (bucket I.layers a) f z := by
  rw [query_eq _ _ (zeta_eq I _)]
  simp only [memo_at,mem_bucket]
  rw [I.layers_eq,I.items_eq,liftRow_eq,advance,layer,states_eq,Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> rfl

/-- Make exactly one decision and, if selected, a single table
for the whole list of b requested outputs. -/
@[noinline] def prepare (I : Index k m) (a b : ℕ) (f : Part k m → ℕ) :
    (Part k m → ℕ) × ℕ :=
  let src := bucket I.layers a
  let q := tableCost k m src.length b
  if b * src.length ≤ q then (liftRow src f,b * src.length)
  else
    let pre := zeta I (memo src f)
    (query pre,q)

theorem prepare_eq (I : Index k m) (a b : ℕ) (f : Part k m → ℕ) :
    prepare I a b f =
      (liftRow (bucket I.layers a) f,cost k m (bucket I.layers a).length b) := by
  rw [prepare,cost]
  dsimp only
  split
  next h => rw [min_eq_left h]
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    exact Prod.ext (funext (query_row I a f)) rfl

end ThreePlane.Compute.LR.Product.Range
