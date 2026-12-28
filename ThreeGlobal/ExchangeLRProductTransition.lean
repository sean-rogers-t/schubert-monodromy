module

public import ThreeGlobal.ExchangeLRProductComplete

/-!
# Binary support transitions

Empty factors, excess area, full output and a pair of overfilled rows
are decided without enumerating any partitions. The remaining branches
inspect only outputs of the right area. A single row uses interlacing.
Other pairs use one multiplication, seeding the more expensive label.

For many transitions in the same rectangle, compute `index k m` once
and use `transitionAt` with that index.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product

variable {k m : ℕ}

/-- One sharable index of the legal shapes in the rectangle. -/
structure Index (k m : ℕ) where
  items : List (Part k m)
  layers : Buckets k m
  items_eq : items = parts k m
  layers_eq : layers = group items

def index (k m : ℕ) : Index k m :=
  let items := parts k m
  ⟨items,group items,rfl,rfl⟩

theorem index_unique (I : Index k m) : I = index k m := by
  obtain ⟨_,_,rfl,rfl⟩ := I
  rfl

theorem mem_bucket (I : Index k m) (b : ℕ) (z : Part k m) :
    z ∈ bucket I.layers b ↔ size z = b := by
  simp [I.layers_eq,I.items_eq,bucket_group,mem_parts]

theorem binary_area {x y z : Part k m} (h : 0 < binary x y z) : size z = size x + size y := by
  by_contra ne
  exact (ne_of_gt h) (product_vanish (l := [x,y]) (z := z) (by simpa using Ne.symm ne))

theorem binary_empty (x z : Part k m) :
    binary x (emptyPart k m) z = if x = z then 1 else 0 := by
  rw [binary_row _ _ _ (fun _ _ => rfl),size_emptyPart]
  simp only [strip_zero]

theorem binary_rectangle (x y : Part k m) :
    binary x y (rectangle k m) = if dual x = y then 1 else 0 := by
  have eq : top [x,y] = product [y] (dual x) := by rw [product,dual_dual]
  rw [binary, ← coefficient_eq (Slice.factor k m), rectangle_coefficient (Slice.factor k m),
    eq, product_single (Slice.factor k m)]
  simp only [eq_comm (a := y)]

theorem binary_obstructed {x y : Part k m} (i : Fin k) (h : m < get x i + get y i.rev)
    (z : Part k m) : binary x y z = 0 := by
  let l := [dual z,x,y]
  change top l = 0
  rw [top]
  split
  · exact Opposite.obstructed ℚ (a := labels l) (i := (1 : Fin 3)) (j := (2 : Fin 3))
      rfl (by decide) i h
  rfl

/-- Direct cases requiring no shape index. -/
def immediate (x y : Part k m) : Option (List (Part k m)) :=
  if size x = 0 then some [y]
  else if size y = 0 then some [x]
  else if k*m < size x + size y then some []
  else if size x + size y = k*m then
    some (if dual x = y then [rectangle k m] else [])
  else if ∃ i, m < get x i + get y i.rev then some []
  else none

theorem immediate_correct {x y : Part k m} {zs : List (Part k m)}
    (h : immediate x y = some zs) (z : Part k m) :
    z ∈ zs ↔ 0 < binary x y z := by
  rw [immediate] at h
  split at h
  next e =>
    cases h
    rw [(empty_iff x).mpr e,binary_comm,binary_empty]
    split <;> simp_all [eq_comm]
  split at h
  next e =>
    cases h
    rw [(empty_iff y).mpr e,binary_empty]
    split <;> simp_all [eq_comm]
  split at h
  next excess =>
    cases h
    refine iff_of_false (by simp) fun pos => ?_
    have := binary_area pos
    have := size_dual_add z
    omega
  split at h
  next full =>
    cases h
    by_cases e : z = rectangle k m
    · subst z
      rw [binary_rectangle]
      split <;> simp_all
    have no : ¬ 0 < binary x y z := fun pos => e (rectangle_of_size ((binary_area pos).trans full))
    exact iff_of_false (by split <;> simp [e]) no
  split at h
  next bad =>
    cases h
    obtain ⟨i,hi⟩ := bad
    simp [binary_obstructed i hi]
  contradiction

/-- Output support with orientation already chosen. -/
def supportRow (I : Index k m) (x y : Part k m) : List (Part k m) :=
  let zs := bucket I.layers (size x + size y)
  if Row y then zs.filter fun z => across x z
  else
    let v := indexed I.items I.layers (seed x) y
    zs.filter fun z => 0 < atPart v.data z

theorem mem_supportRow (I : Index k m) (x y z : Part k m) :
    z ∈ supportRow I x y ↔ 0 < binary x y z := by
  rw [supportRow]
  dsimp only
  split
  next row =>
    simp only [binary_row _ _ _ row,List.mem_filter,mem_bucket,decide_eq_true_eq,strip_iff]
    by_cases h : size z = size x + size y
    · simp only [h,true_and]
      split <;> simp_all
    simp [h,Ne.symm h]
  next _ =>
    have e : atPart (indexed I.items I.layers (seed x) y).data z = binary x y z := by
      rw [I.layers_eq,I.items_eq,indexed_eq,binary_comm]
      exact (multiply_correct (Slice.factor k m) (seed_correct (Slice.factor k m) x) y).2 z
    rw [List.mem_filter,mem_bucket,decide_eq_true_eq,e]
    exact and_iff_right_of_imp binary_area

def oriented (I : Index k m) (x y : Part k m) : List (Part k m) :=
  if level y - size y ≤ level x - size x then supportRow I x y else supportRow I y x

def transitionAt (I : Index k m) (x y : Part k m) : List (Part k m) :=
  match immediate x y with
  | some zs => zs
  | none => oriented I x y

/-- The support of the product of two arbitrary labels, in any codimension. -/
def transition (x y : Part k m) : List (Part k m) :=
  match immediate x y with
  | some zs => zs
  | none => oriented (index k m) x y

theorem transitionAt_eq (I : Index k m) (x y : Part k m) :
    transitionAt I x y = transition x y := by
  rw [index_unique I]
  rfl

theorem mem_transition (x y z : Part k m) :
    z ∈ transition x y ↔ 0 < binary x y z := by
  rw [transition]
  split
  next h => exact immediate_correct h z
  rw [oriented]
  split
  · exact mem_supportRow _ x y z
  rw [binary_comm]
  exact mem_supportRow _ y x z

theorem mem_transitionAt (I : Index k m) (x y z : Part k m) :
    z ∈ transitionAt I x y ↔ 0 < binary x y z := by rw [transitionAt_eq,mem_transition]

theorem extend_support (l : List (Part k m)) (y z : Part k m) :
    0 < product (y :: l) z ↔
      ∃ x, 0 < product l x ∧ z ∈ transition x y := by
  rw [split_one (Slice.factor k m)]
  simp only [mem_transition]
  constructor
  · intro pos
    by_contra none
    have zero (x : Part k m) : product l x * binary x y z = 0 := by
      exact Nat.eq_zero_of_not_pos fun h => none ⟨x,Nat.pos_of_mul_pos_right h,Nat.pos_of_mul_pos_left h⟩
    simp only [zero,Finset.sum_const_zero,lt_self_iff_false] at pos
  rintro ⟨x,a,b⟩
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x,Finset.mem_univ _,Nat.mul_pos a b⟩

theorem nodup_supportRow (I : Index k m) (x y : Part k m) : (supportRow I x y).Nodup := by
  rw [supportRow,I.layers_eq,I.items_eq,bucket_group]
  dsimp only
  split <;> exact ((nodup_parts k m).filter _).filter _

theorem nodup_transition (x y : Part k m) : (transition x y).Nodup := by
  rw [transition]
  split
  next e =>
    rw [immediate] at e
    split_ifs at e <;> cases e <;> simp
  rw [oriented]
  split <;> exact nodup_supportRow ..

end ThreePlane.Compute.LR.Product
