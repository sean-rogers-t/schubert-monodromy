module

public import ThreeGlobal.ExchangeLRHybridSupport

/-! The arithmetic count of adaptive multiplication obtained during evaluation. -/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Hybrid

variable {k m : ℕ}

/-- A fallback can only occur for a non-row multiplier. -/
theorem prefer_row {y : Part k m} (h : Row y) : prefer y := by
  rw [prefer,height,dite_eq_left h]
  have one : Create.branchFactor (min 1 k) = 1 := by
    cases k with
    | zero => rfl
    | succ k => rw [min_eq_left (Nat.succ_le_succ (Nat.zero_le _))]; rfl
  rw [one]
  exact Nat.mul_le_mul (Nat.mul_pos Nat.zero_lt_two (Nat.choose_pos (Nat.le_add_right ..)))
    (Range.cap_le ..)

def paired (I : Index k m) (base : State) (y : Part k m) : State × ℕ :=
  if prefer y then
    let p := Range.paired I base k y
    (⟨base.degree + size y,p.1⟩,p.2)
  else
    let rows := relevant I.layers y (schedule I.items y)
    let p := rows.foldl (fillWithCost I base) (∅,0)
    (⟨size y + base.degree,atRow p.1 y⟩,p.2)

theorem paired_eq (I : Index k m) (base : State) (y : Part k m) :
    paired I base y = (multiply I base y,additions y base.degree) := by
  rw [index_unique I,paired,multiply,additions]
  split
  · rw [Range.paired_eq,Range.multiply_eq]; rfl
  next h =>
    have nr : ¬Row y := mt prefer_row h
    dsimp only
    rw [foldWithCost_eq,Product.additions,workRows,ite_eq_right nr,indexed]
    simp only [ite_eq_right nr,zero_add]
    rfl

def multiplyWithCost (I : Index k m) (p : State × ℕ) (y : Part k m) : State × ℕ :=
  let r := paired I p.1 y
  (r.1,p.2 + r.2)

theorem stepsWithCost_eq (I : Index k m) (base : State) (d : ℕ) (xs : List (Part k m)) :
    xs.foldl (multiplyWithCost I) (base,d) =
      (xs.foldl (multiply I) base,d + total xs base.degree) := by
  induction xs generalizing base d with
  | nil => simp [total]
  | cons y ys ih =>
    rw [List.foldl_cons,List.foldl_cons,multiplyWithCost]
    dsimp only
    rw [paired_eq]
    dsimp only
    rw [ih,total,Nat.add_assoc]
    have e : (multiply I base y).degree = base.degree + size y := by
      rw [multiply]
      split
      · rfl
      exact Nat.add_comm _ _
    rw [e]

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
    degreeWithCost l = (degree l,degreeAdditions l) := by
  rw [degreeWithCost,degree,degreeAdditions]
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
    (degreeWithCost l).2 ≤ (l.length - 2) * budget k m := by
  rw [degreeWithCost_eq]
  exact ⟨degree_correct l,degreeAdditions_budget _⟩

def supportRowWithCost (I : Index k m) (x y : Part k m) : List (Part k m) × ℕ :=
  let zs := bucket I.layers (size x + size y)
  if Row y then (zs.filter fun z => across x z,0)
  else
    let p := paired I (seed x) y
    (zs.filter fun z => 0 < atPart p.1.data z,p.2)

theorem supportRowWithCost_eq (I : Index k m) (x y : Part k m) :
    supportRowWithCost I x y = (supportRow I x y,supportRowAdditions x y) := by
  rw [supportRowWithCost,supportRow,supportRowAdditions]
  dsimp only
  split
  · rfl
  rw [paired_eq]
  rfl

def transitionWithCost (I : Index k m) (x y : Part k m) : List (Part k m) × ℕ :=
  match immediate x y with
  | some zs => (zs,0)
  | none =>
    if level y - size y ≤ level x - size x then supportRowWithCost I x y
    else supportRowWithCost I y x

theorem transitionWithCost_eq (I : Index k m) (x y : Part k m) :
    transitionWithCost I x y = (transition x y,transitionAdditions x y) := by
  rw [← transitionAt_eq I,transitionAt,transitionWithCost,transitionAdditions]
  cases immediate x y with
  | some => rfl
  | none =>
    simp only [← oriented_eq,oriented]
    split <;> exact supportRowWithCost_eq _ _ _

theorem transitionWithCost_spec (I : Index k m) (x y : Part k m) :
    (transitionWithCost I x y).1 = transition x y ∧
    (transitionWithCost I x y).2 ≤ budget k m := by
  rw [transitionWithCost_eq]
  exact ⟨rfl,transitionAdditions_budget _ _⟩

end ThreePlane.Compute.LR.Product.Hybrid
