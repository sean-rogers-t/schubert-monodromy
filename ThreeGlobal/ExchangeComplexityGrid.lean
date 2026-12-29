module

public import ThreeGlobal.ExchangeComplexityDifference
public import ThreeGlobal.ExchangeComplexitySweep

/-!
# Simultaneous recovery for one fixed factor

Each output of a pass is materialized before the next pass begins.
Counters charge initialized cells, horizontal sweep visits and each
difference or grade projection once. They exclude map operations.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Atlas

variable {k m : ℕ} {x p w y z : Part k m} {r i : Fin k}

variable {A : Type}

/-- A fully populated table, with a charge attached to each request.
The value and charge from a request are shared. -/
@[noinline] def tab (xs : List (Part k m)) (f : Part k m → A × ℕ) :
    Std.HashMap (List ℕ) A × ℕ :=
  xs.foldl (fun acc p =>
    let v := f p
    (acc.1.insert (key p) v.1,acc.2 + v.2)) (∅,0)

private theorem stored_aux (xs : List (Part k m)) (f : Part k m → A × ℕ) (a : A)
    (acc : Std.HashMap (List ℕ) A × ℕ) (y : Part k m) :
    let T := xs.foldl (fun acc p =>
      let v := f p
      (acc.1.insert (key p) v.1,acc.2 + v.2)) acc
    T.1.getD (key y) a = if y ∈ xs then (f y).1 else acc.1.getD (key y) a := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Std.HashMap.getD_insert,beq_iff_eq,key_injective.eq_iff,
      List.mem_cons]
    by_cases e : x = y
    · subst x; simp
    simp [e,Ne.symm e]

theorem stored (I : Index k m) (f : Part k m → A × ℕ) (a : A) (y : Part k m) :
    (tab I.items f).1.getD (key y) a = (f y).1 := by
  simpa only [I.items_eq,mem_parts,ite_true,tab] using
    (stored_aux I.items f a (∅,0) y)

private theorem visits_aux (xs : List (Part k m)) (f : Part k m → A × ℕ)
    (acc : Std.HashMap (List ℕ) A × ℕ) {b : ℕ} (ub : ∀ y, (f y).2 ≤ b) :
    let T := xs.foldl (fun acc p =>
      let v := f p
      (acc.1.insert (key p) v.1,acc.2 + v.2)) acc
    T.2 ≤ acc.2 + xs.length*b := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.length_cons,Nat.succ_mul]
    apply (ih _).trans
    dsimp only
    have := ub x
    omega

theorem visits (I : Index k m) (f : Part k m → A × ℕ)
    {b : ℕ} (ub : ∀ y, (f y).2 ≤ b) : (tab I.items f).2 ≤ (k+m).choose k * b := by
  simpa only [I.items_eq,parts_length,tab,Nat.zero_add] using
    (visits_aux I.items f (∅,0) ub)

@[noinline] def grid (I : Index k m) (v : Part k m → Part k m → ℕ) :=
  tab I.items fun p => (memo I.items (v p), I.items.length)

theorem read_grid (I : Index k m) (v : Part k m → Part k m → ℕ) (p z : Part k m) :
    entry (grid I v).1 p z = v p z := by
  rw [entry,atRow,grid,stored]
  dsimp only
  rw [I.items_eq,memo_at,ite_eq_left (mem_parts z)]

theorem grid_cost (I : Index k m) (v : Part k m → Part k m → ℕ) :
    (grid I v).2 ≤ (k+m).choose k ^ 2 := by
  rw [grid,pow_two]
  exact visits _ _ fun _ => le_of_eq (by rw [I.items_eq,parts_length])

@[noinline] def forward (I : Index k m) (T : Table) :=
  tab I.items fun p => (Sweep.horizontal I (entry T p), Sweep.visits I)

theorem forward_cost (I : Index k m) (T : Table) :
    (forward I T).2 ≤ (k+1)*(k+m).choose k ^ 2 := by
  rw [forward,show (k+1)*(k+m).choose k ^ 2 =
    (k+m).choose k * ((k+1)*(k+m).choose k) by ring]
  exact visits _ _ fun _ => (Sweep.visits_eq I).le

def difference (I : Index k m) (T : Table) (i : Fin k) :=
  grid I fun p z => entry T p z -
    if ok : Fits p i then entry T (bump p i ok) z else 0

def backward (I : Index k m) : (a : ℕ) → a ≤ k → Table × ℕ → Table × ℕ
  | 0, _, acc => acc
  | a+1, h, acc =>
    let S := difference I acc.1 ⟨a,h⟩
    backward I a (by omega) (S.1,acc.2+S.2)

theorem backward_cost (I : Index k m) (a : ℕ) (h : a ≤ k) (acc : Table × ℕ) :
    (backward I a h acc).2 ≤ acc.2 + a*(k+m).choose k ^ 2 := by
  induction a generalizing acc with
  | zero => simp [backward]
  | succ a ih =>
    rw [backward,Nat.succ_mul]
    apply (ih _ _).trans
    dsimp only [difference]
    rw [Nat.add_assoc, Nat.add_comm _ (a*_)]
    exact Nat.add_le_add_left (Nat.add_le_add_left (grid_cost ..) _) _

/-- Correctness is required only on the part of each column above its requested row. -/
def Known (x : Part k m) (a : ℕ) (T : Table) : Prop :=
  ∀ p : Part k m, (∀ i, a ≤ i.val → get p i = 0) → ∀ z, entry T p z = binary p x z

def SliceOK (x y z : Part k m) (r : Fin k) (a : ℕ) (T : Table) : Prop :=
  ∀ p, Cone y r p → entry T p z = partialRow x z r a p

theorem first (I : Index k m) (T : Table) (knew : Known x r.val T)
    (tail : ∀ j, r < j → get y j = 0) (grade : size z = size y + size x) :
    SliceOK x y z r r.val (forward I T).1 := by
  intro p c
  have bounded : size (cut y r) ≤ size p := by
    apply area_mono
    intro j
    rw [get_cut]
    split
    next h => exact c.dominates j h
    exact Nat.zero_le _
  have ht := (strip_cut tail).1
  have := bound y r
  have eq : ∀ w, OpenAt r r.val p w ↔ across p w :=
    fun w => ⟨fun h => h.1,fun h => ⟨h,fun j hj lt => by omega⟩⟩
  rw [entry,atRow,forward,stored]
  dsimp only
  rw [Sweep.horizontal_eq]
  simp only [knew p c.short,partialRow,eq]
  exact available (Nat.zero_lt_of_lt r.isLt) (by omega)

end ThreePlane.Compute.LR.Product.Atlas
