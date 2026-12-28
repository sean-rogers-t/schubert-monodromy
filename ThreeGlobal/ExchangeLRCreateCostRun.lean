module

public import ThreeGlobal.ExchangeLRCreateCost
public import ThreeGlobal.ExchangeLRCreateDegree

/-!
# Signed row creation with a running arithmetic count

Count the child computations once. Each output then incurs one signed
summand per child and one test for each element of its source bucket.
The charged and uncharged versions return identical coefficient tables.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Create

variable {k m : ℕ}

@[noinline] def childrenWithCost (y : Part k m) (child : Part k m → Vector × ℕ) :
    Multiset (Part k m × Vector × ℕ) :=
  (choices y).val.map fun v => (v, child v)

/-- The same child vectors serve the signed sum and the count. -/
def createWithCost (I : Index k m) (base : State) : ℕ → Part k m → Vector × ℕ
  | 0, _ => (base.data,0)
  | n+1, y =>
    let outputs := bucket I.layers (base.degree + size y)
    if Row y then
      let source := bucket I.layers base.degree
      memoWithCost outputs (liftRow source (atPart base.data),source.length)
    else
      let c := childrenWithCost y (createWithCost I base n)
      let spent := (c.map fun p => p.2.2).sum
      let step := (c.map fun p => 1 + (bucket I.layers (base.degree + size p.1)).length).sum
      let f := combine I base.degree y (c.map fun p => (p.1,p.2.1))
      let out := memoWithCost outputs (f,step)
      (out.1,spent + out.2)

theorem createWithCost_eq (I : Index k m) (base : State) (n : ℕ) (y : Part k m) :
    createWithCost I base n y = (create I base n y,charge I base.degree n y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [createWithCost,create,charge]
    dsimp only
    split
    · exact memoWithCost_eq _ _
    rw [funext ih,memoWithCost_eq]
    dsimp only
    rw [childrenWithCost,children,Multiset.map_map,Multiset.map_map,Multiset.map_map,
      Finset.sum_add_distrib,← Finset.mul_sum]
    rfl

def multiplyWithCost (I : Index k m) (p : State × ℕ) (y : Part k m) : State × ℕ :=
  let r := createWithCost I p.1 k y
  (⟨p.1.degree + size y,r.1⟩,p.2 + r.2)

theorem stepsWithCost_eq (I : Index k m) (base : State) (d : ℕ) (xs : List (Part k m)) :
    xs.foldl (multiplyWithCost I) (base,d) =
      (xs.foldl (multiply I) base,d + totalCharge I xs base.degree) := by
  induction xs generalizing base d with
  | nil => simp [totalCharge]
  | cons y ys ih =>
    rw [List.foldl_cons,List.foldl_cons,multiplyWithCost]
    dsimp only
    rw [createWithCost_eq,ih,totalCharge,Nat.add_assoc]
    rfl

/-- The top coefficient and its arithmetic charge in one pass. -/
def degreeWithCost (l : List (Part k m)) : ℕ × ℕ :=
  match arrange l with
  | [] => (if k*m = 0 then 1 else 0,0)
  | [x] => (atPart (seed (emptyPart k m)).data (dual x),0)
  | [x,y] => (atPart (seed y).data (dual x),0)
  | x :: y :: z :: zs =>
    let p := (z :: zs).foldl (multiplyWithCost (index k m)) (seed y,0)
    (atPart p.1.data (dual x),p.2)

theorem degreeWithCost_eq (l : List (Part k m)) :
    degreeWithCost l = (degree l,degreeCharge (index k m) l) := by
  rw [degreeWithCost,degree,degreeCharge]
  match arrange l with
  | [] => rfl
  | [x] => rfl
  | [x,y] => rfl
  | x :: y :: z :: zs =>
    dsimp only
    rw [stepsWithCost_eq,zero_add]
    rfl

theorem degreeWithCost_spec (l : List (Part k m)) :
    (degreeWithCost l).1 = top l ∧
    (degreeWithCost l).2 ≤ (l.length - 2) * (5 * 2^(k*(k-1)/2) * ((k+m+1)^(k-1))^2) := by
  rw [degreeWithCost_eq]
  exact ⟨degree_correct l,degreeCharge_le_pow _ _⟩

end ThreePlane.Compute.LR.Product.Create
