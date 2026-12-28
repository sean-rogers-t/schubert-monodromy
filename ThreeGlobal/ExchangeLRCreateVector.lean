module

public import ThreeGlobal.ExchangeLRCreateRule

/-!
# A height recursion computing every output coefficient

All recursive calls keep the same input coefficient vector. The only
rectangle index is shared. Each child is computed once per call.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Create

variable {k m : ℕ}

abbrev Short (n : ℕ) (y : Part k m) := ∀ i : Fin k, n ≤ i.val → get y i = 0

theorem shorter {n : ℕ} {y v : Part k m} (sh : Short (n+1) y) (c : Choice y v) :
    Short n v := by
  intro i hi
  apply Nat.eq_zero_of_le_zero
  refine (c i).1.trans ?_
  rw [tail]
  split
  · exact le_of_eq (sh _ (Nat.succ_le_succ hi))
  exact le_rfl

def create (I : Index k m) (base : State) : ℕ → Part k m → Vector
  | 0, _ => base.data
  | n+1, y =>
    let outputs := bucket I.layers (base.degree + size y)
    if Row y then
      memo outputs (liftRow (bucket I.layers base.degree) (atPart base.data))
    else
      let c := children y (create I base n)
      memo outputs (combine I base.degree y c)

theorem create_eq (I : Index k m) {base : State} {l : List (Part k m)} (ok : Correct base l)
    (n : ℕ) (y : Part k m) (sh : Short n y) (z : Part k m) :
    atPart (create I base n y) z = product (y::l) z := by
  induction n generalizing y z with
  | zero =>
    have row : Row y := fun i _ => sh i (Nat.zero_le _)
    have ar : size y = 0 := Finset.sum_eq_zero fun i _ => sh i (Nat.zero_le _)
    rw [create,ok.2,add_row (Slice.factor k m) _ _ _ row,ar]
    simp [strip_zero]
  | succ n ih =>
    have off (h : size z ≠ base.degree + size y) : product (y::l) z = 0 := by
      apply product_vanish
      rw [List.map_cons,List.sum_cons,← ok.1,Nat.add_comm]
      exact Ne.symm h
    rw [create]
    dsimp only
    split
    next row =>
      simp only [memo_at,mem_bucket]
      split
      next h =>
        rw [funext ok.2,lift_eq I _ _ (d := size y) h.symm,
          add_row (Slice.factor k m) l y z row]
      next h => exact (off h).symm
    simp only [memo_at,mem_bucket]
    split
    next h =>
      exact combine_eq I _ _ _ _ _ h.symm fun v hv =>
        ih v (shorter sh ((mem_choices _ _).mp hv))
    next h => exact (off h).symm

def multiply (I : Index k m) (base : State) (y : Part k m) : State :=
  ⟨base.degree + size y,create I base k y⟩

theorem multiply_correct (I : Index k m) {base : State} {l : List (Part k m)}
    (ok : Correct base l) (y : Part k m) : Correct (multiply I base y) (y::l) := by
  refine ⟨?_,create_eq I ok k y fun i h => (not_le.mpr i.isLt h).elim⟩
  simp [multiply,ok.1,Nat.add_comm]

end ThreePlane.Compute.LR.Product.Create
