module

public import ThreeGlobal.ExchangeComplexityStrip

/-!
# An executable sparse box table

The source fixes a single grade. Every source contributes once at
each of its ancestor keys. A query sums the cells of a disjoint
product cover. Only occupied keys need to be stored.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Dyadic

variable {α : Type} {k m : ℕ}

def depth (m : ℕ) := (m+1).log2 + 1

theorem depth_pos (m : ℕ) : 0 < depth m := Nat.succ_pos _

abbrev Code := List Tile

def grid (keys : α → List Tile) : List α → List Code
  | [] => [[]]
  | i :: is => cross (keys i) (grid keys is)

theorem grid_length (keys : α → List Tile) (n : ℕ)
    (h : ∀ i, (keys i).length ≤ n) (is : List α) :
    (grid keys is).length ≤ n^is.length := by
  induction is with
  | nil => exact le_rfl
  | cons i is ih =>
    rw [grid, cross_length, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h i) ih

def source (x : Part k m) (i : Fin k) := path (depth m) (get x i)

def target (z : Part k m) (i : Fin k) :=
  cover (depth m) (Range.lowerAt z i.val) (get z i + 1)

def ancestors (x : Part k m) := grid (source x) (List.finRange k)

def cells (z : Part k m) := grid (target z) (List.finRange k)

theorem ancestors_length (x : Part k m) : (ancestors x).length ≤ depth m ^ k := by
  simpa only [ancestors, List.length_finRange] using
    grid_length (source x) (depth m) (fun i => (path_length ..).le) (List.finRange k)

theorem cells_length (z : Part k m) : (cells z).length ≤ (2 * depth m) ^ k := by
  simpa only [cells, List.length_finRange] using
    grid_length (target z) (2 * depth m) (fun i => cover_length ..) (List.finRange k)

theorem common_grid (x z : Part k m) (is : List (Fin k)) :
    common (grid (source x) is) (grid (target z) is) =
      if ∀ i ∈ is, Range.lowerAt z i.val ≤ get x i ∧ get x i ≤ get z i then 1 else 0 := by
  induction is with
  | nil => simp [grid,common,mass]
  | cons i is ih =>
    have hb : get z i + 1 < 2 ^ depth m :=
      lt_of_le_of_lt (Nat.succ_le_succ (bound z i)) Nat.lt_log2_self
    rw [grid, grid, common_cross, ih, source, target, common_interval _ _ _ _ hb]
    simp only [List.forall_mem_cons,Nat.lt_succ_iff]
    split_ifs <;> simp_all

theorem common_box (x z : Part k m) :
    common (ancestors x) (cells z) = if across x z then 1 else 0 := by
  have e : (∀ i, Range.lowerAt z i.val ≤ get x i ∧ get x i ≤ get z i) ↔ across x z := by
    constructor
    · intro h
      refine ⟨fun i => (h i).2, fun i hi => ?_⟩
      have hh := (h i).1
      rwa [Range.lowerAt,dite_eq_left hi] at hh
    rintro ⟨upper, lower⟩ i
    refine ⟨?_,upper i⟩
    rw [Range.lowerAt]
    split
    · exact lower i _
    exact Nat.zero_le _
  simp only [ancestors,cells,common_grid,List.mem_finRange,true_implies,e]

abbrev Sparse := Std.HashMap Code ℕ

def insert (n : ℕ) (t : Sparse) (u : Code) : Sparse :=
  t.insert u (t.getD u 0 + n)

def read (t : Sparse) (qs : List Code) : ℕ :=
  mass qs fun q => t.getD q 0

theorem read_insert (n : ℕ) (t : Sparse) (u : Code) (qs : List Code) :
    read (insert n t u) qs = read t qs + (mass qs fun q => if u = q then 1 else 0) * n := by
  rw [read, read, ← mass_mul, ← mass_add]
  apply congrArg (mass qs)
  funext q
  simp only [insert,Std.HashMap.getD_insert,beq_iff_eq]
  by_cases h : u = q
  · simp [h]
  simp [h]

theorem read_updates (n : ℕ) (t : Sparse) (us qs : List Code) :
    read (us.foldl (insert n) t) qs = read t qs + common us qs * n := by
  induction us generalizing t with
  | nil => simp [common,mass]
  | cons u us ih =>
    rw [List.foldl_cons,ih,read_insert,common,common,mass_cons,Nat.add_mul,Nat.add_assoc]

def collect (f : Part k m → ℕ) (t : Sparse) (x : Part k m) : Sparse :=
  (ancestors x).foldl (insert (f x)) t

theorem read_collect (xs : List (Part k m)) (f : Part k m → ℕ) (t : Sparse) (z : Part k m) :
    read (xs.foldl (collect f) t) (cells z) = read t (cells z) + liftRow xs f z := by
  induction xs generalizing t with
  | nil => simp [liftRow]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,collect,read_updates,common_box,Nat.add_assoc]
    by_cases e : across x z <;> simp [liftRow,e]

@[noinline] def build (xs : List (Part k m)) (f : Part k m → ℕ) : Sparse :=
  xs.foldl (collect f) ∅

def query (t : Sparse) (z : Part k m) : ℕ := read t (cells z)

theorem query_eq (xs : List (Part k m)) (f : Part k m → ℕ) (z : Part k m) :
    query (build xs f) z = liftRow xs f z := by
  rw [query,build,read_collect]
  have e : read ∅ (cells z) = 0 := by
    apply mass_zero
    intro _ _
    exact Std.HashMap.getD_empty
  rw [e,zero_add]

end ThreePlane.Compute.LR.Product.Dyadic
