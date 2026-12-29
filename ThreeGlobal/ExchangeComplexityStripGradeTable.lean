module

public import ThreeGlobal.ExchangeComplexityStripGrade

/-!
# One omitted coordinate in each mixed box

At a pivot, require the previous rows to violate the upper bounds
and the following rows to satisfy them. Reverse the first coordinates
so that one ordinary prefix table answers this mixed query. The source
and target use offsets differing by one to encode strict inequality.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Grade

open ThreePlane.Compute.LR.Product.Dyadic (mass mass_nil mass_cons mass_add)

variable {α : Type} {k m : ℕ}

def increment (code : α → Address) (f : α → ℕ) (a : Vector) (x : α) : Vector :=
  let z := code x
  a.insert z (a.getD z 0 + f x)

theorem increment_eq (xs : List α) (code : α → Address) (f : α → ℕ) (a : Vector) (u : Address) :
    (xs.foldl (increment code f) a).getD u 0 =
      a.getD u 0 + mass xs fun x => if code x = u then f x else 0 := by
  induction xs generalizing a with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,increment,mass_cons]
    simp only [Std.HashMap.getD_insert,beq_iff_eq]
    by_cases eq : code x = u
    · simp [eq,add_assoc]
    simp [eq]

@[noinline] def build (n d : ℕ) (xs : List α) (code : α → Address) (f : α → ℕ) : Block :=
  let a := xs.foldl (increment code f) ∅
  tabulate n d fun u => a.getD u 0

theorem build_eq (n d : ℕ) (xs : List α) (code : α → Address) (f : α → ℕ)
    (len : ∀ x, (code x).length = d) (z : Address) (hz : Valid n d z) :
    lookup (build n d xs code f) z =
      mass xs fun x => if Below (code x) z then f x else 0 := by
  rw [build]
  refine tabulate_eq xs d _ code f len ?_ z hz
  intro u
  simp only [increment_eq,Std.HashMap.getD_empty,zero_add]

abbrev Rows (k : ℕ) := List (Fin k)

def address (c : ℕ) (l r : Rows k) (x : Part k m) :=
  (l.map fun i => c - get x i) ++ r.map (get x)

theorem address_length (c : ℕ) (l r : Rows k) (x : Part k m) :
    (address c l r x).length = l.length + r.length := by
  simp only [address,List.length_append,List.length_map]

theorem address_valid (l r : Rows k) (z : Part k m) :
    Valid (m+2) (l.length + r.length) (address m l r z) := by
  refine ⟨address_length ..,?_⟩
  intro j hj
  rcases List.mem_append.mp hj with a|a
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
    omega
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
  have := bound z i
  omega

def Test (l r : Rows k) (x z : Part k m) :=
  (∀ i ∈ l, get z i < get x i) ∧ (∀ i ∈ r, get x i ≤ get z i)

instance (l r : Rows k) (x z : Part k m) : Decidable (Test l r x z) := by
  unfold Test
  infer_instance

theorem below_right (r : Rows k) (x z : Part k m) :
    Below (r.map (get x)) (r.map (get z)) ↔ ∀ i ∈ r, get x i ≤ get z i := by
  induction r with
  | nil => simp [Below]
  | cons i r ih => simp only [List.map_cons,below_cons,ih,List.forall_mem_cons]

theorem address_iff (l r : Rows k) (x z : Part k m) :
    Below (address (m+1) l r x) (address m l r z) ↔ Test l r x z := by
  induction l with
  | nil =>
    change Below (r.map (get x)) (r.map (get z)) ↔ _
    rw [below_right]
    simp [Test]
  | cons i l ih =>
    have e : m+1 - get x i ≤ m - get z i ↔ get z i < get x i := by
      have := bound z i
      omega
    change Below ((m+1-get x i) :: address (m+1) l r x)
      ((m-get z i) :: address m l r z) ↔ _
    rw [below_cons,ih,e]
    simp only [Test,List.forall_mem_cons,and_assoc]

def demand (xs : List (Part k m)) (f : Part k m → ℕ) (z : Part k m) (l r : Rows k) :=
  mass xs fun x => if Test l r x z then f x else 0

def mixed (xs : List (Part k m)) (f : Part k m → ℕ) (l r : Rows k) :=
  build (m+2) (l.length + r.length) xs (address (m+1) l r) f

theorem mixed_eq (xs : List (Part k m)) (f : Part k m → ℕ) (l r : Rows k) (z : Part k m) :
    lookup (mixed xs f l r) (address m l r z) = demand xs f z l r := by
  rw [mixed,build_eq _ _ xs _ f (address_length (m+1) l r) _ (address_valid l r z)]
  simp only [demand,address_iff]

/-- The omitted coordinate either satisfies the bound or violates it. -/
theorem pivot (xs : List (Part k m)) (f : Part k m → ℕ) (z : Part k m)
    (l r : Rows k) (i : Fin k) :
    demand xs f z l r = demand xs f z l (i::r) + demand xs f z (i::l) r := by
  rw [demand,demand,demand,← mass_add]
  apply congrArg (mass xs)
  funext x
  by_cases v : get x i ≤ get z i
  · simp [Test,v,not_lt_of_ge v]
  simp [Test,v,lt_of_not_ge v]

end ThreePlane.Compute.LR.Product.Grade
