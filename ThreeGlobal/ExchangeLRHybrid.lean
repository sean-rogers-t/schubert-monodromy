module

public import ThreeGlobal.ExchangeLRRangeCost

/-!
# Adaptive multiplication

The signed recursion pays for the height of the multiplier.
Compare the worst-case charge of the batched signed recursion with
that of triangular elimination independently at every multiplication. No enumeration of the
recursion tree enters this decision.
-/

@[expose] public section
namespace ThreePlane.Compute.LR.Product.Hybrid

variable {k m : ℕ}

def height (y : Part k m) : ℕ :=
  if h : Row y then min 1 k else (last y h).val + 1

theorem short (y : Part k m) : Create.Short (height y) y := by
  intro i hi
  rw [height] at hi
  split at hi
  next h => exact h i (by have := i.isLt; omega)
  next h => exact after_last h i hi

theorem height_le (y : Part k m) : height y ≤ k := by
  rw [height]
  split
  · exact min_le_right _ _
  next h => exact (last y h).isLt

def width (k m : ℕ) := (k-1+m).choose (k-1)

def prefer (y : Part k m) : Prop :=
  Create.branchFactor (height y) * Range.cap k m (width k m) ≤
    2 * (k+m).choose k * width k m ^ 2

instance (y : Part k m) : Decidable (prefer y) := by
  unfold prefer
  infer_instance

def multiply (I : Index k m) (base : State) (y : Part k m) : State :=
  if prefer y then Range.multiply I base y else indexed I.items I.layers base y

theorem indexed_correct (I : Index k m) {base : State} {l : List (Part k m)}
    (ok : Correct base l) (y : Part k m) : Correct (indexed I.items I.layers base y) (y::l) := by
  rw [I.layers_eq,I.items_eq,indexed_eq]
  exact Product.multiply_correct (Slice.factor k m) ok y

theorem multiply_correct (I : Index k m) {base : State} {l : List (Part k m)}
    (ok : Correct base l) (y : Part k m) : Correct (multiply I base y) (y::l) := by
  rw [multiply]
  split
  · rw [Range.multiply_eq]
    exact Create.multiply_correct I ok y
  exact indexed_correct I ok y

theorem steps_correct (I : Index k m) {l : List (Part k m)} {v : State}
    (h : Correct v l) (ys : List (Part k m)) :
    Correct (ys.foldl (multiply I) v) (ys.reverse ++ l) := by
  induction ys generalizing l v with
  | nil => exact h
  | cons y ys ih =>
    rw [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (multiply_correct I h y)

def accumulate : List (Part k m) → State
  | [] => seed (emptyPart k m)
  | [x] => seed x
  | x :: y :: ys => (y :: ys).foldl (multiply (index k m)) (seed x)

theorem accumulate_correct (l : List (Part k m)) :
    Correct (accumulate l) l := by
  match l with
  | [] => exact seed_empty
  | [x] => exact seed_correct (Slice.factor k m) x
  | x :: y :: ys =>
    have h := steps_correct (index k m) (seed_correct (Slice.factor k m) x) (y :: ys)
    exact h.perm (List.reverse_cons (a := x) (as := y :: ys) ▸ List.reverse_perm _)

def coefficient (xs : List (Part k m)) (z : Part k m) : ℕ :=
  atPart (accumulate (arrange xs)).data z

theorem coefficient_correct (xs : List (Part k m)) (z : Part k m) :
    coefficient xs z = product xs z :=
  ((accumulate_correct _).perm (arrange_perm xs)).2 z

/-- Save the first label as a final coefficient request. A second label
provides the seed. At most length minus two multiplications remain. -/
def degree (l : List (Part k m)) : ℕ :=
  match arrange l with
  | [] => if k*m = 0 then 1 else 0
  | x::xs => atPart (accumulate xs).data (dual x)

theorem degree_correct (l : List (Part k m)) : degree l = top l := by
  rw [degree,← top_perm (arrange_perm l)]
  split
  next e =>
    rw [e,← rectangle_coefficient (Slice.factor k m),Product.coefficient_correct]
    change _ = product [] (rectangle k m)
    rw [product_nil,size_rectangle]
  next x xs e => rw [e,(accumulate_correct xs).2,product,dual_dual]

theorem degree_eq (l : List (Part k m)) : degree l = Product.degree l :=
  (degree_correct l).trans (Product.degree_correct l).symm

end ThreePlane.Compute.LR.Product.Hybrid
