module

public import ThreeGlobal.ExchangeComplexityStrip

/-!
# Dense prefixes after one coordinate has been removed

A rank d grid has n^d cells. Split off the first coordinate. Make
one table for each slice, then for each remaining address store an
array of the cumulative sums across the slices. This takes one base
lookup and d prefix updates per grid cell. Only the final hash table
of arrays survives for queries.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Grade

open ThreePlane.Compute.LR.Product.Dyadic (mass mass_nil mass_cons mass_append mass_swap cross cross_length)

variable {α : Type}

abbrev Address := List ℕ

def grid (n : ℕ) : ℕ → List Address
  | 0 => [[]]
  | d+1 => cross (List.range n) (grid n d)

theorem grid_length (n d : ℕ) : (grid n d).length = n^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [grid,cross_length,ih,List.length_range,pow_succ']

def Valid (n d : ℕ) (z : Address) := z.length = d ∧ ∀ i ∈ z, i < n

theorem valid_cons {n d i : ℕ} {z : Address} :
    Valid n (d+1) (i::z) ↔ i < n ∧ Valid n d z := by
  simp [Valid,and_left_comm]

theorem mem_grid {n d : ℕ} {z : Address} (h : Valid n d z) : z ∈ grid n d := by
  induction d generalizing z with
  | zero => simp [grid,List.eq_nil_of_length_eq_zero h.1]
  | succ d ih =>
    cases z with
    | nil => simp [Valid] at h
    | cons i z =>
      obtain ⟨hi,hz⟩ := valid_cons.mp h
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨z,ih hz,rfl⟩⟩

abbrev Block := Std.HashMap Address (Array ℕ)

def lookup (table : Block) : Address → ℕ
  | [] => ((table.getD [] #[])[0]?).getD 0
  | i::xs => ((table.getD xs #[])[i+1]?).getD 0

def rows (xs : List Address) (f : Address → Array ℕ) : Block :=
  xs.foldr (fun x t => t.insert x (f x)) ∅

theorem rows_eq (xs : List Address) (f : Address → Array ℕ) {x : Address} (h : x ∈ xs) :
    (rows xs f).getD x #[] = f x := by
  induction xs with
  | nil => contradiction
  | cons u xs ih =>
    rw [show rows (u::xs) f = (rows xs f).insert u (f u) by rfl]
    simp only [Std.HashMap.getD_insert,beq_iff_eq]
    by_cases e : u = x
    · simp [e]
    rw [ite_eq_right e]
    exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))

def values (columns : List Block) (tail : Address) : Array ℕ :=
  ((columns.map fun t => lookup t tail).scanl (· + ·) 0).toArray

@[noinline] def tabulate (n : ℕ) : ℕ → (Address → ℕ) → Block
  | 0, f => (∅ : Block).insert [] #[f []]
  | d+1, f =>
    let columns := (List.range n).map fun i => tabulate n d (fun us => f (i::us))
    rows (grid n d) (values columns)

theorem lookup_nil (n : ℕ) (f : Address → ℕ) :
    lookup (tabulate n 0 f) [] = f [] := by
  simp [lookup,tabulate]

theorem lookup_cons {n d i : ℕ} {z : Address} (f : Address → ℕ)
    (hi : i < n) (hz : Valid n d z) :
    lookup (tabulate n (d+1) f) (i::z) =
      mass (List.range (i+1)) fun j => lookup (tabulate n d (fun us => f (j::us))) z := by
  rw [lookup,tabulate]
  dsimp only
  rw [rows_eq _ _ (mem_grid hz),values,List.getElem?_toArray,List.getElem?_scanl]
  simp only [List.length_map,List.length_range,ite_eq_left (show i+1 ≤ n from hi),
    Option.getD_some,← List.map_take,List.take_range,min_eq_left (show i+1 ≤ n from hi),
    List.map_map,Function.comp_def,mass,List.sum_eq_foldl]

/-- Base reads plus the number of additions in all prefix scans. -/
def visits (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => (List.range n).length * visits n d + (grid n d).length * (List.range n).length

theorem visits_eq (n d : ℕ) : visits n d = (d+1) * n^d := by
  induction d with
  | zero => simp [visits]
  | succ d ih =>
    rw [visits,ih,grid_length,List.length_range,pow_succ]
    ring

abbrev Below (a b : Address) := ∀ t ∈ a.zip b, t.1 ≤ t.2

theorem below_cons (i j : ℕ) (xs ys : Address) :
    Below (i::xs) (j::ys) ↔ i ≤ j ∧ Below xs ys := by
  simp [Below]

theorem mass_pick (n i a : ℕ) :
    (mass (List.range n) fun j => if i = j then a else 0) = if i < n then a else 0 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [List.range_succ,mass_append,ih,mass_cons,mass_nil]
    split_ifs <;> omega

/-- Any point list, including repeated addresses. Coordinates of points
may exceed the grid, since they cannot contribute to a valid query. -/
theorem tabulate_eq {n : ℕ} (xs : List α) (d : ℕ) (f : Address → ℕ)
    (code : α → Address) (weight : α → ℕ) (len : ∀ x, (code x).length = d)
    (data : ∀ u, f u = mass xs fun x => if code x = u then weight x else 0)
    (z : Address) (hz : Valid n d z) :
    lookup (tabulate n d f) z =
      mass xs fun x => if Below (code x) z then weight x else 0 := by
  induction d generalizing f code weight z with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hz.1,lookup_nil,data]
    apply congrArg (mass xs)
    funext x
    simp [List.eq_nil_of_length_eq_zero (len x),Below]
  | succ d ih =>
    cases z with
    | nil => simp [Valid] at hz
    | cons i z =>
      obtain ⟨hi,hz⟩ := valid_cons.mp hz
      let h (x : α) := (code x).headD 0
      let t (x : α) := (code x).tail
      have decomp (x : α) : code x = h x :: t x := by
        have l := len x
        unfold h t
        cases eq : code x with
        | nil => simp [eq] at l
        | cons => rfl
      have eq (j : ℕ) :
          lookup (tabulate n d (fun us => f (j::us))) z =
            mass xs fun x => if Below (t x) z then (if h x = j then weight x else 0) else 0 := by
        refine ih _ t (fun x => if h x = j then weight x else 0) ?_ ?_ z hz
        · intro x
          have l := len x
          rw [decomp,List.length_cons] at l
          exact Nat.succ.inj l
        intro u
        rw [data]
        apply congrArg (mass xs)
        funext x
        rw [decomp]
        simp only [List.cons.injEq]
        split_ifs <;> simp_all
      rw [lookup_cons f hi hz]
      simp only [eq]
      rw [mass_swap _ _ (fun j x => if Below (t x) z then
        (if h x = j then weight x else 0) else 0)]
      apply congrArg (mass xs)
      funext x
      rw [decomp]
      by_cases e : Below (t x) z
      · simp only [ite_eq_left e,mass_pick,below_cons,and_iff_left e,Nat.lt_succ_iff]
      simp only [e,ite_false,below_cons,and_false]
      exact Dyadic.mass_zero _ _ fun _ _ => rfl

end ThreePlane.Compute.LR.Product.Grade
