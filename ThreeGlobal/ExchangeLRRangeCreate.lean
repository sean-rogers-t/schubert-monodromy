module

public import ThreeGlobal.ExchangeLRRangeLift

/-! Combine the batched strip operator with signed row creation. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Range

open Create (sign choices)

variable {k m : ℕ}

/-- Reserve a term for each signed addition, independently of strip method. -/
def charge (I : Index k m) (b : ℕ) : ℕ → Part k m → ℕ
  | 0, _ => 0
  | n+1, y =>
    let out := (bucket I.layers (b + size y)).length
    if Row y then cost k m (bucket I.layers b).length out
    else ∑ v ∈ choices y, (charge I b n v +
      (out + cost k m (bucket I.layers (b + size v)).length out))

abbrev Prepared (k m : ℕ) := (Part k m → ℕ) × ℕ

/-- Both the child vectors and the corresponding query functions
are materialized before scanning the output list. -/
@[noinline] def children (I : Index k m) (b out : ℕ) (y : Part k m)
    (child : Part k m → Vector × ℕ) : Multiset (Part k m × Prepared k m) :=
  (choices y).val.map fun v =>
    let r := child v
    let p := prepare I (b + size v) out (atPart r.1)
    (v,p.1,r.2 + (out + p.2))

def combine (y : Part k m) (c : Multiset (Part k m × Prepared k m)) (z : Part k m) : ℕ :=
  (c.map fun p => sign y p.1 * (p.2.1 z : ℤ)).sum.toNat

def paired (I : Index k m) (base : State) : ℕ → Part k m → Vector × ℕ
  | 0, _ => (base.data,0)
  | n+1, y =>
    let zs := bucket I.layers (base.degree + size y)
    if Row y then
      let p := prepare I base.degree zs.length (atPart base.data)
      (memo zs p.1,p.2)
    else
      let c := children I base.degree zs.length y (paired I base n)
      (memo zs (combine y c),(c.map fun p => p.2.2).sum)

theorem paired_eq (I : Index k m) (base : State) (n : ℕ) (y : Part k m) :
    paired I base n y = (Create.create I base n y,charge I base.degree n y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [paired,Create.create,charge]
    dsimp only
    split
    · rw [prepare_eq]
    rw [funext ih,children,Create.children]
    simp only [prepare_eq,Multiset.map_map]
    refine Prod.ext ?_ rfl
    dsimp only
    apply congrArg (memo _)
    funext z
    rw [combine,Create.combine,Multiset.map_map,Multiset.map_map]
    rfl

def multiply (I : Index k m) (base : State) (y : Part k m) : State :=
  ⟨base.degree + size y,(paired I base k y).1⟩

theorem multiply_eq (I : Index k m) (base : State) (y : Part k m) :
    multiply I base y = Create.multiply I base y := by
  rw [multiply,paired_eq]
  rfl

end ThreePlane.Compute.LR.Product.Range
