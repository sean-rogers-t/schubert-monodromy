module

public import ThreeGlobal.ExchangeComplexityGrid

/-!
# All structure constants in a single rectangle

For each seed x start at the empty multiplier. Recover every multiplier
through successive row heights. A layer consists of the forward strip
sweep in z, backward differences in p, and one grade projection.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas

variable {k m : ℕ} {x p w y z : Part k m} {r i : Fin k}

theorem undo (I : Index k m) (tail : ∀ j, r < j → get y j = 0)
    (grade : size z = size y + size x) (a : ℕ) (ha : a ≤ r.val) (acc : Table × ℕ)
    (known : SliceOK x y z r a acc.1) :
    SliceOK x y z r 0 (backward I a (ha.trans r.isLt.le) acc).1 := by
  induction a generalizing acc with
  | zero => exact known
  | succ a ih =>
    let j : Fin k := ⟨a,ha.trans r.isLt.le⟩
    have hi : j < r := ha
    rw [backward]
    apply ih (Nat.le_of_succ_le ha)
    intro p c
    change entry (difference I acc.1 j).1 p z = _
    rw [difference,read_grid,known p c]
    change partialRow x z r (j.val+1) p - _ = _
    rw [balance c tail grade hi]
    split
    next ok =>
      rw [known _ (c.raise hi ok),Nat.add_sub_cancel]
    exact Nat.sub_zero _

def extend (I : Index k m) (x : Part k m) (r : Fin k) (T : Table) : Table × ℕ :=
  let S := backward I r.val r.isLt.le (forward I T)
  let U := grid I fun y z =>
    if size z = size y + size x then entry S.1 (cut y r) z else 0
  (U.1,S.2+U.2)

theorem extend_eq (I : Index k m) {T : Table} (e : Known x r.val T) :
    Known x (r.val+1) (extend I x r T).1 := by
  intro y hy z
  have tail : ∀ j, r < j → get y j = 0 := fun j hj => hy j hj
  have cone : Cone y r (cut y r) := by
    refine ⟨fun j hj => ?_,fun j hj => ?_⟩
    · rw [get_cut,ite_eq_right (not_lt.mpr hj)]
    rw [get_cut,ite_eq_left hj]
  dsimp only [extend]
  rw [read_grid]
  split
  next grade =>
    exact (undo I tail grade r.val le_rfl (forward I T)
      (first I T e tail grade) _ cone).trans (collapse tail grade)
  next bad => exact (Nat.eq_zero_of_not_pos (fun h => bad (binary_area h))).symm

theorem extend_cost (I : Index k m) (x : Part k m) (r : Fin k) (T : Table) :
    (extend I x r T).2 ≤ (2*k+2) * (k+m).choose k ^ 2 := by
  dsimp only [extend]
  apply (Nat.add_le_add ((backward_cost ..).trans
    (Nat.add_le_add (forward_cost ..) (Nat.mul_le_mul_right _ r.isLt.le))) (grid_cost ..)).trans_eq
  ring

def rows (I : Index k m) (x : Part k m) : (a : ℕ) → a ≤ k → Table × ℕ
  | 0, _ => grid I fun _ z => if x = z then 1 else 0
  | a+1, h =>
    let T := rows I x a (Nat.le_of_succ_le h)
    let U := extend I x ⟨a,h⟩ T.1
    (U.1,T.2+U.2)

theorem rows_eq (I : Index k m) (x : Part k m) (a : ℕ) (ha : a ≤ k) :
    Known x a (rows I x a ha).1 := by
  induction a with
  | zero =>
    intro y hy z
    have eq : y = emptyPart k m := get_injective (funext fun i => hy i (Nat.zero_le _))
    rw [rows,read_grid,eq,binary_comm,binary_empty]
  | succ a ih => exact extend_eq (r := ⟨a,ha⟩) I (ih (Nat.le_of_succ_le ha))

theorem rows_cost (I : Index k m) (x : Part k m) (a : ℕ) (ha : a ≤ k) :
    (rows I x a ha).2 ≤ (1+a*(2*k+2)) * (k+m).choose k ^ 2 := by
  induction a with
  | zero => simpa only [rows,Nat.zero_mul,Nat.add_zero,Nat.one_mul] using
      (grid_cost I (fun _ z => if x = z then 1 else 0))
  | succ a ih =>
    rw [rows]
    exact (Nat.add_le_add (ih (Nat.le_of_succ_le ha)) (extend_cost ..)).trans_eq (by ring)

abbrev Tensor := Std.HashMap (List ℕ) Table

@[noinline] def build (I : Index k m) : Tensor × ℕ :=
  tab I.items fun x => rows I x k le_rfl

def coeff (T : Tensor) (x y z : Part k m) : ℕ := entry (T.getD (key x) ∅) y z

def multiplier (k : ℕ) := 1 + k*(2*k+2)

theorem tensor (I : Index k m) :
    (∀ x y z : Part k m, coeff (build I).1 x y z = binary x y z) ∧
      (build I).2 ≤ multiplier k * (k+m).choose k ^ 3 := by
  constructor
  · intro x y z
    rw [coeff,build,stored,binary_comm]
    exact rows_eq I x k le_rfl y (fun i hi => (i.isLt.not_ge hi).elim) z
  exact (visits I (fun x => rows I x k le_rfl)
    (fun x => rows_cost I x k le_rfl)).trans_eq (by unfold multiplier; ring)

end ThreePlane.Compute.LR.Product.Atlas
